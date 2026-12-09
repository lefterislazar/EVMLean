import Ethereum.Transaction
import Ethereum.Requests
import Ethereum.State.Withdrawal

/-!
# Blocks

The block-level state transition (the Yellow Paper's `Π`): header validity,
the system calls, the transactions, withdrawals and requests of a block, and
block validity. `applyBlock` is the entry point: it adds a block to a
`BlockChain`, and `applyBlockRLP` does so for an RLP-encoded block.
-/

namespace Ethereum

namespace EVM

/--
A system call (EIP-4788, EIP-2935, EIP-7002, EIP-7251): a message call from
`SYSTEM_ADDRESS` to `contract` that is not charged to the block. A checked call
(the request contracts) invalidates the block when the contract has no code or
the call fails. An unchecked call to an account without code does nothing.
-/
def executeSystemCall
  (fork : Fork)
  (env : BlockEnv)
  (σ : AccountMap)
  (contract : AccountAddress)
  (input : ByteArray)
  (checked : Bool)
  : Except Exception (AccountMap × ByteArray)
:= do
  let header := env.header
  let code := σ.get? contract |>.option .empty (·.code)
  if code.isEmpty then
    if checked then throw <| .BlockException .SYSTEM_CONTRACT_EMPTY
    return (σ, .empty)
  let (σ, _, _, success, output) :=
    Θ fork
      σ
      σ
      default
      SYSTEM_ADDRESS
      SYSTEM_ADDRESS
      contract
      (.Code code)
      (.ofNat SYSTEM_TRANSACTION_GAS)
      (.ofNat header.baseFeePerGas)
      ⟨0⟩
      ⟨0⟩
      input
      0
      header
      []
      env.blockHashes
      true
  if checked ∧ ¬success then throw <| .BlockException .SYSTEM_CONTRACT_CALL_FAILED
  pure (σ, output)

/-- EIP-7934 (Osaka): the maximum RLP size of a block. -/
def MAX_RLP_BLOCK_SIZE : ℕ := 10485760 - 2097152

/-- The parent, in `chain`, of the block with header `header`. -/
def findParent (chain : BlockChain) (header : BlockHeader) : Except Exception ProcessedBlock := do
  if header.parentHash = ⟨0⟩ then
    throw <| .BlockException .UNKNOWN_PARENT_ZERO
  let some parent := chain.find? header.parentHash
    | throw <| .BlockException .UNKNOWN_PARENT
  pure parent

/--
The validity of `header` against `parent`, the header of its parent, that does
not depend on executing the block, checked before its transactions:
transaction validity uses the header's `baseFeePerGas`, `gasLimit` and
`excessBlobGas`.
-/
def validateHeader
  (fork : Fork)
  (parent : BlockHeader)
  (header : BlockHeader)
  : Except Exception Unit
:= do
  let P_Hₗ := parent.gasLimit

  let ρ := 2; let τ := P_Hₗ / ρ; let ε := 8
  let νStar :=
    if parent.gasUsed < τ then
      (parent.baseFeePerGas * (τ - parent.gasUsed)) / τ
    else
      (parent.baseFeePerGas * (parent.gasUsed - τ)) / τ
  let ν :=
    if parent.gasUsed < τ then νStar / ε else max (νStar / ε) 1
  let expectedBaseFeePerGas :=
    if parent.gasUsed = τ then parent.baseFeePerGas else
    if parent.gasUsed < τ then parent.baseFeePerGas - ν else
      parent.baseFeePerGas + ν
  if
    header.gasLimit < 5000
      ∨ header.gasLimit ≥ P_Hₗ + P_Hₗ / 1024
      ∨ header.gasLimit ≤ P_Hₗ - P_Hₗ / 1024
  then
    throw <| .BlockException .INVALID_GASLIMIT
  if header.baseFeePerGas ≠ expectedBaseFeePerGas then
    throw <| .BlockException .INVALID_BASEFEE_PER_GAS
  if calcExcessBlobGas fork parent != header.excessBlobGas then
    throw <| .BlockException .INCORRECT_EXCESS_BLOB_GAS
  -- EIP-7685: Prague headers, and only those, commit to the requests.
  if fork.spec.eip7685 != header.requestsHash.isSome then
    throw <| .BlockException .INVALID_REQUESTS
  /-
    Cancun `validate_header` rejects a block before applying its transactions
    when the header's gas used exceeds its gas limit (`GAS_USED_OVERFLOW`).
    This is distinct from `GAS_ALLOWANCE_EXCEEDED`, which is raised later when
    an individual transaction's gas limit does not fit in the gas still
    available in the block.
    Keep this after the gas-limit bounds check: `GasLimitIsZero` also has
    gas used above the limit, and that block is `INVALID_GASLIMIT`.
  -/
  if header.gasUsed > header.gasLimit then
    throw <| .BlockException .GAS_USED_OVERFLOW

/--
Block validity after executing the block: the remaining header checks and
the header's commitments to the resulting state `σ`, and to the logs,
transactions, withdrawals, receipts and, from Prague, requests of the block,
which its execution accumulates in `output`.
-/
def validateBlock
  (fork : Fork)
  (parentHeader : BlockHeader)
  (block : DeserializedBlock)
  (σ : AccountMap)
  (output : BlockOutput)
  : Except Exception Unit
:= do

  let MAX_BLOB_GAS_PER_BLOCK := fork.spec.blobSchedule.maxBlobGas
  let blobGasUsed ← block.transactions.array.foldlM (init := 0) λ blobSum t ↦ do
    let blobSum := blobSum + getTotalBlobGas t
    if blobSum > MAX_BLOB_GAS_PER_BLOCK then
      throw <| .TransactionException .TYPE_3_TX_MAX_BLOB_GAS_ALLOWANCE_EXCEEDED
    pure blobSum

  if output.gasUsed ≠ block.blockHeader.gasUsed then
    throw <| .BlockException .INVALID_GAS_USED
  if block.blockHeader.timestamp ≤ parentHeader.timestamp then
    throw <| .BlockException .INVALID_BLOCK_TIMESTAMP_OLDER_THAN_PARENT
  if block.blockHeader.number ≠ parentHeader.number + 1 then
    throw <| .BlockException .INVALID_BLOCK_NUMBER
  if block.blockHeader.extraData.size > 32 then
    throw <| .BlockException .EXTRA_DATA_TOO_BIG
  if block.blockHeader.gasLimit > 0x7fffffffffffffff then
    throw <| .BlockException .GASLIMIT_TOO_BIG
  if block.blockHeader.difficulty != 0 then
    throw <| .BlockException .IMPORT_IMPOSSIBLE_DIFFICULTY_OVER_PARIS
  -- KEC (RLP []) = 0x1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347
  if
    0x1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347
      != block.blockHeader.ommersHash.toNat
  then
    throw <| .BlockException .IMPORT_IMPOSSIBLE_UNCLES_OVER_PARIS
  -- The body has no ommers either: a header can commit to none and the
  -- body still list some.
  if ¬block.ommers.isEmpty then
    throw <| .BlockException .IMPORT_IMPOSSIBLE_UNCLES_OVER_PARIS

  if blobGasUsed != block.blockHeader.blobGasUsed.toNat then
      throw <| .BlockException .INCORRECT_BLOB_GAS_USED

  if blobGasUsed > MAX_BLOB_GAS_PER_BLOCK then
    throw <| .BlockException .BLOB_GAS_USED_ABOVE_LIMIT

  if block.withdrawals.trieRoot ≠ block.blockHeader.withdrawalsRoot then
    throw <| .BlockException .INVALID_WITHDRAWALS_ROOT

  let computedStateHash : UInt256 :=
    stateTrieRoot σ.toPersistentAccountMap
    |>.option 0 fromByteArrayBigEndian
    |> .ofNat
  if block.blockHeader.stateRoot ≠ computedStateHash then
    throw <| .BlockException .INVALID_STATE_ROOT

  let expectedBloom := block.blockHeader.logsBloom
  let actualBloom := bloomFilter output.logs.join
  if expectedBloom ≠ actualBloom then
    throw <| .BlockException .INVALID_LOG_BLOOM
  if block.transactions.trieRoot ≠ block.blockHeader.transRoot then
    throw <| .BlockException .INVALID_TRANSACTIONS_ROOT

  let receiptsRoot :=
    TransactionReceipt.computeTrieRoot <|
      output.receipts.map TransactionReceipt.toTrieValue
  if receiptsRoot ≠ some block.blockHeader.receiptRoot then
    throw <| .BlockException .INVALID_RECEIPTS_ROOT

  -- EIP-7685 (Prague)
  if fork.spec.eip7685 then
    let requestsHash ←
      (computeRequestsHash output.requests).mapError λ _ ↦ .BlockException .INVALID_REQUESTS
    if block.blockHeader.requestsHash ≠ some requestsHash then
      throw <| .BlockException .INVALID_REQUESTS

  pure ()

/--
The effects of a block's body on `σ`, the state after its parent: the
EIP-4788 and EIP-2935 system calls, the `transactions`, the `withdrawals`
and, from Prague, the system calls that collect the EIP-7685 requests.
Returns the state after the block and the `BlockOutput` that `validateBlock`
checks against the header.
-/
def applyBody
  (fork : Fork)
  (env : BlockEnv)
  (σ : AccountMap)
  (transactions : Array Transaction)
  (withdrawals : Array Withdrawal)
  : Except Exception (AccountMap × BlockOutput)
:= do
  let header := env.header
  -- EIP-4788 beacon block root
  let (σ, _) ←
    executeSystemCall fork env σ BEACON_ROOTS_ADDRESS header.parentBeaconBlockRoot false
  -- EIP-2935 (Prague): parent block hash
  let (σ, _) ←
    if fork.spec.eip2935 then
      executeSystemCall fork env σ HISTORY_STORAGE_ADDRESS header.parentHash.toByteArray false
    else pure (σ, .empty)

  -- Transactions execution
  let (σ, output) ←
    transactions.foldlM
      (λ (σ, output) T ↦ applyTransaction fork chainId env σ output T)
      (σ, {})

  -- Withdrawals execution
  let σ := applyWithdrawals σ withdrawals

  -- EIP-7685 (Prague): requests
  if fork.spec.eip7685 then
    let deposits ←
      (depositRequests output.logs).mapError λ _ ↦
        .BlockException .INVALID_DEPOSIT_EVENT_LAYOUT
    let (σ, withdrawalRequests) ←
      executeSystemCall fork env σ WITHDRAWAL_REQUEST_ADDRESS .empty true
    let (σ, consolidationRequests) ←
      executeSystemCall fork env σ CONSOLIDATION_REQUEST_ADDRESS .empty true
    pure
      ( σ
      , { output with
            requests := [(0, deposits), (1, withdrawalRequests), (2, consolidationRequests)]
        }
      )
  else
    pure (σ, output)

/--
Adds `block` to `chain`. The block's fork follows from `config` and its
timestamp. The block executes on the state after its parent, which may be any
block of `chain`.
-/
def applyBlock
  (config : ChainConfig)
  (chain : BlockChain)
  (block : DeserializedBlock)
  : Except Exception BlockChain
:= do
  let header := block.blockHeader
  let fork := config.activeFork header.timestamp
  if fork.spec.eip7934 ∧ block.size > MAX_RLP_BLOCK_SIZE then
    throw <| .BlockException .RLP_BLOCK_LIMIT_EXCEEDED
  let parent ← findParent chain header
  validateHeader fork parent.blockHeader header
  let env : BlockEnv := ⟨header, parent.recentHashes⟩
  let (σ, output) ←
    applyBody fork env parent.σ block.transactions.array block.withdrawals.array
  validateBlock fork parent.blockHeader block σ output
  pure <| chain.push parent block.hash header σ

/-- Adds the RLP-encoded block `rlp` to `chain` (`applyBlock`). -/
def applyBlockRLP
  (config : ChainConfig)
  (chain : BlockChain)
  (rlp : ByteArray)
  : Except Exception BlockChain
:= do
  applyBlock config chain (← deserializeBlock rlp)

end EVM

end Ethereum
