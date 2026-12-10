import Ethereum.Wheels
import Ethereum.UInt256
import Ethereum.State.BlockHeader
import Ethereum.Maps.AccountMap

namespace Ethereum

/--
What the executions in a block depend on, besides the state: the chain id,
the fields of the block's header that the EVM reads, and the hashes of the
block's most recent ancestors (at most 256, oldest first and the parent
last), for `BLOCKHASH`.
-/
structure BlockEnv where
  chainId               : ℕ
  blockGasLimit         : ℕ
  blockHashes           : Array UInt256
  coinbase              : AccountAddress
  number                : ℕ
  baseFeePerGas         : ℕ
  time                  : ℕ
  prevRandao            : UInt256
  excessBlobGas         : UInt64
  parentBeaconBlockRoot : ByteArray
  deriving Inhabited

/-- The environment of the block with header `header` on the chain `chainId`. -/
def BlockEnv.ofHeader (chainId : ℕ) (blockHashes : Array UInt256) (header : BlockHeader) :
    BlockEnv :=
  { chainId
    blockGasLimit := header.gasLimit
    blockHashes
    coinbase := header.beneficiary
    number := header.number
    baseFeePerGas := header.baseFeePerGas
    time := header.timestamp
    prevRandao := header.prevRandao
    excessBlobGas := header.excessBlobGas
    parentBeaconBlockRoot := header.parentBeaconBlockRoot
  }

/-- The EIP-4844 blob base fee of the block, under the blob schedule of `fork`. -/
def BlockEnv.blobGasPrice (fork : Fork) (env : BlockEnv) : ℕ :=
  Ethereum.blobGasPrice fork env.excessBlobGas.toNat

/--
What the executions in a transaction depend on, besides the block: its
sender `Iₒ`, its effective gas price `Iₚ`, the versioned hashes of its blobs
(EIP-4844) and the state `σ₀` at its start, whose storage `SSTORE` compares
the current storage with.
-/
structure TransactionEnv where
  origin              : AccountAddress
  gasPrice            : ℕ
  σ₀                  : AccountMap
  blobVersionedHashes : List ByteArray
  deriving Inhabited

/--
The execution environment `I`. Section 9.3.
- `codeOwner` `Iₐ`
- `source`    `Iₛ`
- `weiValue`  `Iᵥ`
- `calldata`  `I_d`
- `code`      `I_b`
- `depth`     `Iₑ`
- `perm`      `I_w`
- `block`     the environment of the block, with `I_H`
- `tx`        the environment of the transaction, with `Iₒ`, `Iₚ` and `σ₀`
-/
structure ExecutionEnv where
  codeOwner : AccountAddress
  source    : AccountAddress
  weiValue  : UInt256
  calldata  : ByteArray
  code      : ByteArray
  depth     : Fin 1025
  perm      : Bool
  block     : BlockEnv
  tx        : TransactionEnv
  deriving Inhabited

def prevRandao (e : ExecutionEnv) : UInt256 :=
  e.block.prevRandao

def basefee (e : ExecutionEnv) : UInt256 :=
  .ofNat e.block.baseFeePerGas

def ExecutionEnv.getBlobGasprice (fork : Fork) (e : ExecutionEnv) : UInt256 :=
  .ofNat (e.block.blobGasPrice fork)

def blobhash (e : ExecutionEnv) (i : UInt256) : UInt256 :=
  e.tx.blobVersionedHashes[i.toNat]?.option ⟨0⟩
    (.ofNat ∘ fromByteArrayBigEndian)

end Ethereum
