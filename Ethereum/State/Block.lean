import Mathlib.Data.Finset.Basic

import Ethereum.State.BlockHeader
import Ethereum.State.Transaction
import Ethereum.State.Withdrawal

namespace Ethereum

instance : Repr (Finset BlockHeader) := ⟨λ _ _ ↦ "Dummy Repr for ommers. TODO - change this :)."⟩

structure Transactions where
  trieRoot : ByteArray
  array : Array Transaction
deriving BEq, Inhabited, Repr

structure Withdrawals where
  trieRoot : ByteArray
  array : Array Withdrawal
deriving BEq, Inhabited, Repr

/--
A block, decoded from its RLP encoding. `hash` is the hash of its header and
`size` the size of its encoding (EIP-7934).
-/
structure DeserializedBlock where
  hash         : UInt256
  blockHeader  : BlockHeader
  transactions : Transactions
  ommers       : Array BlockHeader
  withdrawals  : Withdrawals
  size         : ℕ
deriving BEq, Inhabited, Repr

/--
A block of the chain, with the state after it and the hashes of the most
recent blocks up to it (at most 256, oldest first and the block itself last),
which are the `BLOCKHASH` history of its children.
-/
structure ProcessedBlock where
  hash         : UInt256
  blockHeader  : BlockHeader
  σ            : AccountMap
  recentHashes : Array UInt256
deriving Inhabited

/--
The blocks known to the chain, from its genesis block, in the order they were added.
-/
structure BlockChain where
  blocks : Array ProcessedBlock
deriving Inhabited

namespace BlockChain

/-- The chain of the genesis block `hash`, with header `header` and state `σ`. -/
def genesis (hash : UInt256) (header : BlockHeader) (σ : AccountMap) : BlockChain :=
  ⟨#[⟨hash, header, σ, #[hash]⟩]⟩

/-- The block `hash` of the chain, if it has one. -/
def find? (chain : BlockChain) (hash : UInt256) : Option ProcessedBlock :=
  -- Usually the block sought is the last one added.
  chain.blocks.findRev? (·.hash = hash)

/-- The last block added to the chain. -/
def head? (chain : BlockChain) : Option ProcessedBlock :=
  chain.blocks.back?

/-- Adds the block `hash`, a child of `parent`, with header `header` and state `σ`. -/
def push
  (chain : BlockChain)
  (parent : ProcessedBlock)
  (hash : UInt256)
  (header : BlockHeader)
  (σ : AccountMap)
  : BlockChain
:=
  let hashes := parent.recentHashes.push hash
  let recentHashes := hashes.extract (hashes.size - 256) hashes.size
  ⟨chain.blocks.push ⟨hash, header, σ, recentHashes⟩⟩

end BlockChain

/--
What the execution of a block depends on, other than the state and the fork:
its header and the hashes of its most recent ancestors (at most 256, oldest
first and the parent last), for `BLOCKHASH`.
-/
structure BlockEnv where
  header      : BlockHeader
  blockHashes : Array UInt256

/--
What the execution of a block's body accumulates, for its validation against
the header: the gas and blob gas of its transactions, their receipts and logs,
and, from Prague, its EIP-7685 requests, by type.
-/
structure BlockOutput where
  gasUsed     : ℕ := 0
  blobGasUsed : ℕ := 0
  receipts    : Array TransactionReceipt := #[]
  logs        : LogSeries := #[]
  requests    : List (UInt8 × ByteArray) := []
deriving Inhabited

/-!
## Decoding blocks

`deserializeBlock` accepts only well-formed blocks: canonical RLP (see
`oneStepRLP`) of the shape of a block, whose fields have the types of the
execution specs. A scalar has no leading zeros (zero is the empty byte array)
and fits its type, and a hash, address, bloom or nonce has its exact size.
-/

/-- The scalar `b`: an integer without leading zeros, below `bound`. Throws `e` otherwise. -/
def validateScalar (b : ByteArray) (bound : ℕ) (e : EVM.Exception) : Except EVM.Exception ℕ := do
  if b[0]? = some 0 then throw e
  let n := fromByteArrayBigEndian b
  if n ≥ bound then throw e
  pure n

/-- The scalar `b`, of any size, without leading zeros. Throws `e` otherwise. -/
def validateNat (b : ByteArray) (e : EVM.Exception) : Except EVM.Exception ℕ := do
  if b[0]? = some 0 then throw e
  pure (fromByteArrayBigEndian b)

def validateUInt256 (b : ByteArray) (e : EVM.Exception) : Except EVM.Exception UInt256 :=
  UInt256.ofNat <$> validateScalar b UInt256.size e

def validateUInt64 (b : ByteArray) (e : EVM.Exception) : Except EVM.Exception UInt64 :=
  UInt64.ofNat <$> validateScalar b UInt64.size e

/-- The byte array `b` of exactly `size` bytes. Throws `e` otherwise. -/
def validateBytes (b : ByteArray) (size : ℕ) (e : EVM.Exception) : Except EVM.Exception ByteArray :=
  if b.size = size then pure b else throw e

/-- The 32-byte hash `b`. -/
def validateHash (b : ByteArray) (e : EVM.Exception) : Except EVM.Exception UInt256 := do
  pure <| .ofNat <| fromByteArrayBigEndian (← validateBytes b 32 e)

def validateAccountAddress
  (a : ByteArray)
  (e : EVM.Exception)
  : Except EVM.Exception AccountAddress
:= do
  pure <| .ofNat <| fromByteArrayBigEndian (← validateBytes a 20 e)

/-- The recipient `t` of a transaction: an address, or empty for a contract creation. -/
def validateRecipient
  (t : ByteArray)
  (e : EVM.Exception)
  : Except EVM.Exception (Option AccountAddress)
:=
  if t.isEmpty then pure none else some <$> validateAccountAddress t e

def deserializeBlock
  (rlp : ByteArray)
  : Except EVM.Exception DeserializedBlock
:= do
  let (hash, header, transactionTrieRoot, ts, os, withdrawalTrieRoot, ws) ←
    Option.toExceptWith malformed do
      let .inr [headerRLP, transactionsRLP, ommersRLP, withdrawalsRLP] ← oneStepRLP rlp | none
      let hash : UInt256 := .ofNat <| fromByteArrayBigEndian <| KEC headerRLP
      let header ← deserializeRLP headerRLP
      let (.inr transactions) ← oneStepRLP transactionsRLP | none
      let getTrieSnd (t : ByteArray) : Option ByteArray := do
        match ← oneStepRLP t with
          | .inl typePlusPayload => typePlusPayload
          | .inr _ => t
      let transactionTrieRoot ←
        Transaction.computeTrieRoot (← transactions.toArray.mapM getTrieSnd)
      let ts ← transactions.mapM deserializeRLP
      let (.inr ommers) ← oneStepRLP ommersRLP | none
      let os ← ommers.mapM deserializeRLP
      let (.inr withdrawals) ← oneStepRLP withdrawalsRLP | none
      let withdrawalTrieRoot ← Withdrawal.computeTrieRoot withdrawals.toArray
      let ws ← withdrawals.mapM deserializeRLP
      pure (hash, header, transactionTrieRoot, ts, os, withdrawalTrieRoot, ws)
  pure
    { hash
      blockHeader := ← parseHeader header
      transactions := ⟨transactionTrieRoot, Array.mk (← ts.mapM parseTransaction)⟩
      ommers := Array.mk (← os.mapM parseHeader)
      withdrawals := ⟨withdrawalTrieRoot, Array.mk (← ws.mapM parseWithdrawal)⟩
      size := rlp.size
    }
 where
  /-- A block whose RLP is not of the shape of a block, or whose fields do not have their types. -/
  malformed : EVM.Exception := .BlockException .RLP_STRUCTURES_ENCODING

  parseWithdrawal : 𝕋 → Except EVM.Exception Withdrawal
    | .𝕃 [.𝔹 globalIndex, .𝔹 validatorIndex, .𝔹 recipient, .𝔹 amount] => do
      pure <|
        .mk
          (← validateUInt64 globalIndex (.BlockException .RLP_INVALID_FIELD_OVERFLOW_64))
          (← validateUInt64 validatorIndex (.BlockException .RLP_INVALID_FIELD_OVERFLOW_64))
          (← validateAccountAddress recipient (.BlockException .RLP_INVALID_ADDRESS))
          (← validateUInt64 amount (.BlockException .RLP_INVALID_FIELD_OVERFLOW_64))
    | _ => throw malformed

  parseAccessListEntry : 𝕋 → Except EVM.Exception (AccountAddress × Array UInt256)
    | .𝕃 [.𝔹 accountAddress, .𝕃 storageKeys] => do
      let storageKeys ← storageKeys.mapM λ
        | .𝔹 key => validateHash key malformed
        | .𝕃 _ => throw malformed
      pure
        ( ← validateAccountAddress accountAddress (.BlockException .RLP_INVALID_ADDRESS)
        , Array.mk storageKeys
        )
    | _ => throw malformed

  parseBlobVersionedHash : 𝕋 → Except EVM.Exception ByteArray
    | .𝔹 hash => validateBytes hash 32 malformed
    | .𝕃 _ => throw malformed

  parseAuthorization : 𝕋 → Except EVM.Exception Authorization
    | .𝕃 [.𝔹 chainId, .𝔹 address, .𝔹 nonce, .𝔹 yParity, .𝔹 r, .𝔹 s] => do
      let e := .TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT
      -- The authorization nonce is a `uint64` and `yParity` a `uint8`.
      let nonce ← validateUInt64 nonce e
      let yParity ← validateScalar yParity (2 ^ 8) e
      let _ ← validateUInt256 r e
      let _ ← validateUInt256 s e
      pure
        { chainId := ← validateUInt256 chainId e
          address := ← validateAccountAddress address e
          nonce := .ofNat nonce.toNat
          yParity := .ofNat yParity
          r
          s
        }
    | _ => throw <| .TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT

  /--
  The fields that every transaction type has. The gas limit and the fees are
  unbounded in the execution specs; the model holds them in 256 bits.
  -/
  parseBase
    (nonce : ByteArray) (nonceBound : ℕ) (gasLimit recipient value p r s : ByteArray)
    : Except EVM.Exception Transaction.Base
  := do
    -- The signature values are 256-bit scalars, which the model keeps as bytes.
    let _ ← validateUInt256 r malformed
    let _ ← validateUInt256 s malformed
    pure
      { nonce := .ofNat (← validateScalar nonce nonceBound malformed)
        gasLimit := ← validateUInt256 gasLimit malformed
        recipient := ← validateRecipient recipient (.BlockException .RLP_INVALID_ADDRESS)
        value := ← validateUInt256 value (.TransactionException .RLP_INVALID_VALUE)
        r
        s
        data := p
      }

  /-- The fields of the transaction types with an access list (EIP-2930). -/
  parseWithAccessList
    (chainId : ByteArray) (accessList : List 𝕋) (y : ByteArray)
    : Except EVM.Exception Transaction.WithAccessList
  := do
    pure
      { chainId := .ofNat (← validateScalar chainId UInt64.size malformed)
        accessList := ← accessList.mapM parseAccessListEntry
        yParity := ← validateUInt256 y malformed
      }

  parseTransaction : 𝕋 → Except EVM.Exception Transaction
    | .𝔹 typePlusPayload => -- Transaction type > 0
      match (typePlusPayload[0]? : Option UInt8), deserializeRLP (typePlusPayload.extract 1 typePlusPayload.size) with
        | some 4, some -- Type 4 transactions (EIP-7702)
          (.𝕃
            [ .𝔹 chainId
            , .𝔹 nonce
            , .𝔹 maxPriorityFeePerGas
            , .𝔹 maxFeePerGas
            , .𝔹 gasLimit
            , .𝔹 recipient
            , .𝔹 value
            , .𝔹 p
            , .𝕃 accessList
            , .𝕃 authorizationList
            , .𝔹 y
            , .𝔹 r
            , .𝔹 s
            ]) => do
            let base ← parseBase nonce UInt64.size gasLimit recipient value p r s
            let withAccessList ← parseWithAccessList chainId accessList y
            let dynamic : DynamicFeeTransaction :=
              .mk base withAccessList
                (← validateUInt256 maxFeePerGas malformed)
                (← validateUInt256 maxPriorityFeePerGas malformed)
            pure <| .setCode <|
              SetCodeTransaction.mk dynamic (← authorizationList.mapM parseAuthorization)
        | some 3, some -- Type 3 transactions
          (.𝕃
            [ .𝔹 chainId
            , .𝔹 nonce
            , .𝔹 maxPriorityFeePerGas
            , .𝔹 maxFeePerGas
            , .𝔹 gasLimit
            , .𝔹 recipient
            , .𝔹 value
            , .𝔹 p
            , .𝕃 accessList
            , .𝔹 maxFeePerBlobGas
            , .𝕃 blobVersionedHashes
            , .𝔹 y
            , .𝔹 r
            , .𝔹 s
            ]
          ) => do
            let base ← parseBase nonce UInt256.size gasLimit recipient value p r s
            let withAccessList ← parseWithAccessList chainId accessList y
            let dynamic : DynamicFeeTransaction :=
              .mk base withAccessList
                (← validateUInt256 maxFeePerGas malformed)
                (← validateUInt256 maxPriorityFeePerGas malformed)
            pure <| .blob <|
              BlobTransaction.mk
                dynamic
                (← validateUInt256 maxFeePerBlobGas malformed)
                (← blobVersionedHashes.mapM parseBlobVersionedHash)
        | some 2, some -- Type 2 transactions
          (.𝕃
            [ .𝔹 chainId
            , .𝔹 nonce
            , .𝔹 maxPriorityFeePerGas
            , .𝔹 maxFeePerGas
            , .𝔹 gasLimit
            , .𝔹 recipient
            , .𝔹 value
            , .𝔹 p
            , .𝕃 accessList
            , .𝔹 y
            , .𝔹 r
            , .𝔹 s
            ]
          ) => do
            let base ← parseBase nonce UInt256.size gasLimit recipient value p r s
            let withAccessList ← parseWithAccessList chainId accessList y
            pure <| .dynamic <|
              DynamicFeeTransaction.mk base withAccessList
                (← validateUInt256 maxFeePerGas malformed)
                (← validateUInt256 maxPriorityFeePerGas malformed)
        | some 1, some -- Type 1 transactions
          (.𝕃
            [ .𝔹 chainId
            , .𝔹 nonce
            , .𝔹 gasPrice
            , .𝔹 gasLimit
            , .𝔹 recipient
            , .𝔹 value
            , .𝔹 p
            , .𝕃 accessList
            , .𝔹 y
            , .𝔹 r
            , .𝔹 s
            ]
          ) => do
            let base ← parseBase nonce UInt256.size gasLimit recipient value p r s
            let withAccessList ← parseWithAccessList chainId accessList y
            pure <| .access <|
              AccessListTransaction.mk base withAccessList ⟨← validateUInt256 gasPrice malformed⟩
        | _, _ => throw malformed
    | .𝕃
      [ .𝔹 nonce
      , .𝔹 gasPrice
      , .𝔹 gasLimit
      , .𝔹 recipient
      , .𝔹 value
      , .𝔹 p
      , .𝔹 w
      , .𝔹 r
      , .𝔹 s
      ] => do
        let base ← parseBase nonce UInt256.size gasLimit recipient value p r s
        pure <| .legacy <|
          LegacyTransaction.mk base
            ⟨← validateUInt256 gasPrice malformed⟩
            (← validateUInt256 w malformed)
    | _ => throw malformed

  /--
  A header of Cancun (20 fields) or of Prague and later (21 fields, with the
  EIP-7685 `requestsHash`). Whether the fields match the block's fork is
  checked with the block (`validateHeader`).
  -/
  parseHeader : 𝕋 → Except EVM.Exception BlockHeader
    | .𝕃
      ( .𝔹 parentHash
      :: .𝔹 ommersHash
      :: .𝔹 coinbase
      :: .𝔹 stateRoot
      :: .𝔹 transactionsRoot
      :: .𝔹 receiptsRoot
      :: .𝔹 bloom
      :: .𝔹 difficulty
      :: .𝔹 number
      :: .𝔹 gasLimit
      :: .𝔹 gasUsed
      :: .𝔹 timestamp
      :: .𝔹 extraData
      :: .𝔹 prevRandao
      :: .𝔹 nonce
      :: .𝔹 baseFeePerGas
      :: .𝔹 withdrawalsRoot
      :: .𝔹 blobGasUsed
      :: .𝔹 excessBlobGas
      :: .𝔹 parentBeaconBlockRoot
      :: rest
      ) => do
        let requestsHash ←
          match rest with
            | [] => pure none
            | [.𝔹 requestsHash] => some <$> validateBytes requestsHash 32 malformed
            | _ => throw malformed
        pure
          { parentHash := ← validateHash parentHash malformed
            ommersHash := ← validateHash ommersHash malformed
            beneficiary := ← validateAccountAddress coinbase malformed
            stateRoot := ← validateHash stateRoot malformed
            transRoot := ← validateBytes transactionsRoot 32 malformed
            receiptRoot := ← validateBytes receiptsRoot 32 malformed
            logsBloom := ← validateBytes bloom 256 malformed
            difficulty := ← validateNat difficulty malformed
            number := ← validateNat number malformed
            gasLimit := ← validateNat gasLimit malformed
            gasUsed := ← validateNat gasUsed malformed
            timestamp := ← validateScalar timestamp UInt256.size malformed
            extraData
            nonce := .ofNat <| fromByteArrayBigEndian (← validateBytes nonce 8 malformed)
            prevRandao := ← validateHash prevRandao malformed
            baseFeePerGas := ← validateNat baseFeePerGas malformed
            parentBeaconBlockRoot := ← validateBytes parentBeaconBlockRoot 32 malformed
            withdrawalsRoot := ← validateBytes withdrawalsRoot 32 malformed
            blobGasUsed := ← validateUInt64 blobGasUsed malformed
            excessBlobGas := ← validateUInt64 excessBlobGas malformed
            requestsHash
          }
    | _ => throw malformed

end Ethereum
