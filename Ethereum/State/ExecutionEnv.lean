import Ethereum.Wheels
import Ethereum.UInt256
import Ethereum.State.BlockHeader

namespace Ethereum

/--
The execution envorinment `I` `ExecutionEnv`. Section 9.3.
- `codeOwner` `Iₐ`
- `sender`    `Iₒ`
- `source`    `Iₛ`
- `weiValue`  `Iᵥ`
- `calldata` `I_d`
- `code`      `I_b`
- `gasPrice`  `Iₚ`
- `header`    `I_H`
- `depth`     `Iₑ`
- `perm`      `I_w`
- `blobVersionedHashes` the versioned hashes of the transaction's blobs (EIP-4844)
- `blockHashes` the hashes of the most recent ancestors of the block, at most
  256, oldest first and the parent last, for `BLOCKHASH`
-/
structure ExecutionEnv where
  codeOwner : AccountAddress
  sender    : AccountAddress
  source    : AccountAddress
  weiValue  : UInt256
  calldata : ByteArray
  code      : ByteArray
  gasPrice  : ℕ
  header    : BlockHeader
  depth     : Fin 1025
  perm      : Bool
  blobVersionedHashes : List ByteArray
  blockHashes : Array UInt256
  deriving Inhabited

def prevRandao (e : ExecutionEnv) : UInt256 :=
  e.header.prevRandao

def basefee (e : ExecutionEnv) : UInt256 :=
  .ofNat e.header.baseFeePerGas

def ExecutionEnv.getBlobGasprice (fork : Fork) (e : ExecutionEnv) : UInt256 :=
  .ofNat (e.header.getBlobGasprice fork)

def blobhash (e : ExecutionEnv) (i : UInt256) : UInt256 :=
  e.blobVersionedHashes[i.toNat]?.option ⟨0⟩
    (.ofNat ∘ fromByteArrayBigEndian)

end Ethereum
