import Ethereum.State.Transaction
import Ethereum.State.BlockHeader
import Ethereum.State.ExecutionEnv

namespace Ethereum

def Transaction.to? : Transaction → Option AccountAddress
  | .legacy t | .access t | .dynamic t | .blob t | .setCode t => t.recipient

def Transaction.data : Transaction → ByteArray
  | .legacy t | .access t | .dynamic t | .blob t | .setCode t => t.data

def VERSIONED_HASH_VERSION_KZG : UInt8 := 1

def getTotalBlobGas (t : Transaction) : ℕ :=
  match t with
  | .blob t => GAS_PER_BLOB * t.blobVersionedHashes.length
  | _ => 0

def Transaction.blobVersionedHashes (t : Transaction) : List ByteArray :=
  match t with
  | .blob t => t.blobVersionedHashes
  | _ => []

/-- The blob fee of `t` in a block with excess blob gas `excessBlobGas` (EIP-4844). -/
def calcBlobFee (fork : Fork) (excessBlobGas : UInt64) (t : Transaction) : ℕ :=
  getTotalBlobGas t * blobGasPrice fork excessBlobGas.toNat

end Ethereum
