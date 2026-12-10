import Mathlib.Data.List.AList

import Ethereum.UInt256
import Ethereum.Wheels
import Ethereum.State.TrieRoot
import Ethereum.State.Substate

namespace Ethereum

open Batteries (RBMap RBSet)

-- "All transaction types specify a number of common fields:"
/--
`BaseTransaction`. Section 4.3.

- `nonce`     `n`
- `gasLimit`  `g`
- `recipinet` `t`
- `value`     `v`
- `r`         `r`
- `s`         `s`
- `data`      `d/i`
-/
structure Transaction.Base where
  nonce           : UInt256
  gasLimit        : UInt256
  recipient       : Option AccountAddress
  value           : UInt256
  r               : ByteArray
  s               : ByteArray
  data            : ByteArray
deriving BEq, Repr

-- "EIP-2930 (type 1) and EIP-1559 (type 2) transactions also have:""
/--
`AccessList`. EIP-2930.
- `chainId`    `c`
- `accessList` `A`
- `yParity`    `y`
-/
structure Transaction.WithAccessList where
  chainId : UInt256
  accessList : List (AccountAddress × Array UInt256)
  yParity : UInt256
deriving BEq, Repr

-- "type 0 and type 1 transactions specify gas price as a single value:"
/--
`WithGasPrice`. Section 4.3.
- `gasPrice` `p`
-/
structure Transaction.WithGasPrice where
  gasPrice : UInt256
deriving BEq, Repr

-- Legacy transactions do not have an `accessList`, while `chainId` and `yParity` for legacy transactions are combined into a single value:
/--
Type 0: `LegacyTransaction`. Section 4.3.
- `nonce`     `n`
- `gasLimit`  `g`
- `recipinet` `t`
- `value`     `v`
- `r`         `r`
- `s`         `s`
- `data`      `d/i`
- `gasPrice` `p`
- `w` `w`
-/
structure LegacyTransaction extends Transaction.Base, Transaction.WithGasPrice where
  w: UInt256
deriving BEq, Repr

/-- Type 1: `AccessListTransaction`
- `nonce`     `n`
- `gasLimit`  `g`
- `recipinet` `t`
- `value`     `v`
- `r`         `r`
- `s`         `s`
- `data`      `d/i`
- `chainId`    `c`
- `accessList` `A`
- `yParity`    `y`
- `gasPrice` `p`
-/
structure AccessListTransaction
  extends Transaction.Base, Transaction.WithAccessList, Transaction.WithGasPrice
deriving BEq, Repr

/--
Type 2: `DynamicFeeTransaction`
- `nonce`                `n`
- `gasLimit`             `g`
- `recipinet`            `t`
- `value`                `v`
- `r`                    `r`
- `s`                    `s`
- `data`                 `d/i`
- `chainId`              `c`
- `accessList`           `A`
- `yParity`              `y`
- `maxFeePerGas`         `m`
- `maxPriorityFeePerGas` `f`
-/
structure DynamicFeeTransaction extends Transaction.Base, Transaction.WithAccessList where
  maxFeePerGas         : UInt256
  maxPriorityFeePerGas : UInt256
deriving BEq, Repr

structure BlobTransaction extends DynamicFeeTransaction where
  maxFeePerBlobGas  : UInt256
  blobVersionedHashes : List ByteArray
deriving BEq, Repr

/-- An EIP-7702 authorization tuple, signed by the delegating account. -/
structure Authorization where
  chainId : UInt256
  address : AccountAddress
  nonce   : UInt256
  yParity : UInt256
  r       : ByteArray
  s       : ByteArray
deriving BEq, Repr

/-- Type 4: EIP-7702 `SetCodeTransaction` (Prague). -/
structure SetCodeTransaction extends DynamicFeeTransaction where
  authorizationList : List Authorization
deriving BEq, Repr

inductive Transaction where
  | legacy  : LegacyTransaction → Transaction
  | access  : AccessListTransaction → Transaction
  | dynamic : DynamicFeeTransaction → Transaction
  | blob    : BlobTransaction → Transaction
  | setCode : SetCodeTransaction → Transaction
deriving BEq, Repr

def Transaction.base : Transaction → Transaction.Base
  | legacy t => t.toBase
  | access t => t.toBase
  | dynamic t => t.toBase
  | blob t => t.toBase
  | setCode t => t.toBase

def Transaction.getAccessList : Transaction → List (AccountAddress × Array UInt256)
  | legacy _ => []
  | access t => t.accessList
  | dynamic t => t.accessList
  | blob t => t.accessList
  | setCode t => t.accessList

def Transaction.type : Transaction → UInt8
  | .legacy  _ => 0
  | .access  _ => 1
  | .dynamic _ => 2
  | .blob _ => 3
  | .setCode _ => 4

def Transaction.authorizationList : Transaction → List Authorization
  | .setCode t => t.authorizationList
  | _ => []

/-! ### Encoding -/

/-- An entry of an access list (EIP-2930) as RLP: `[address, [storageKey, …]]`. -/
def accessEntryTo𝕋 : AccountAddress × Array UInt256 → 𝕋
  | (a, keys) => .𝕃 [.𝔹 a.toByteArray, .𝕃 (keys.toList.map (.𝔹 ∘ UInt256.toByteArray))]

/-- An access list (EIP-2930) as RLP. -/
def accessListTo𝕋 (accessList : List (AccountAddress × Array UInt256)) : 𝕋 :=
  .𝕃 (accessList.map accessEntryTo𝕋)

/-- An authorization (EIP-7702) as RLP. -/
def Authorization.to𝕋 (a : Authorization) : 𝕋 :=
  .𝕃
    [ .𝔹 (BE a.chainId.toNat)
    , .𝔹 a.address.toByteArray
    , .𝔹 (BE a.nonce.toNat)
    , .𝔹 (BE a.yParity.toNat)
    , .𝔹 a.r
    , .𝔹 a.s
    ]

/--
The fields of `T` that its sender signs, in their RLP order: all of them but
the signature (`w`, `r`, `s` for a legacy transaction and `yParity`, `r`, `s`
for the others).
-/
def Transaction.unsignedFields (T : Transaction) : List 𝕋 :=
  let recipient (t : Transaction.Base) : 𝕋 :=
    -- A contract creation has the empty byte array as recipient.
    .𝔹 (t.recipient.option .empty AccountAddress.toByteArray)
  match T with
    | .legacy t =>
      [ .𝔹 (BE t.nonce.toNat)
      , .𝔹 (BE t.gasPrice.toNat)
      , .𝔹 (BE t.gasLimit.toNat)
      , recipient t.toBase
      , .𝔹 (BE t.value.toNat)
      , .𝔹 t.data
      ]
    | .access t =>
      [ .𝔹 (BE t.chainId.toNat)
      , .𝔹 (BE t.nonce.toNat)
      , .𝔹 (BE t.gasPrice.toNat)
      , .𝔹 (BE t.gasLimit.toNat)
      , recipient t.toBase
      , .𝔹 (BE t.value.toNat)
      , .𝔹 t.data
      , accessListTo𝕋 t.accessList
      ]
    | .dynamic t =>
      [ .𝔹 (BE t.chainId.toNat)
      , .𝔹 (BE t.nonce.toNat)
      , .𝔹 (BE t.maxPriorityFeePerGas.toNat)
      , .𝔹 (BE t.maxFeePerGas.toNat)
      , .𝔹 (BE t.gasLimit.toNat)
      , recipient t.toBase
      , .𝔹 (BE t.value.toNat)
      , .𝔹 t.data
      , accessListTo𝕋 t.accessList
      ]
    | .blob t =>
      [ .𝔹 (BE t.chainId.toNat)
      , .𝔹 (BE t.nonce.toNat)
      , .𝔹 (BE t.maxPriorityFeePerGas.toNat)
      , .𝔹 (BE t.maxFeePerGas.toNat)
      , .𝔹 (BE t.gasLimit.toNat)
      , recipient t.toBase
      , .𝔹 (BE t.value.toNat)
      , .𝔹 t.data
      , accessListTo𝕋 t.accessList
      , .𝔹 (BE t.maxFeePerBlobGas.toNat)
      , .𝕃 (t.blobVersionedHashes.map .𝔹)
      ]
    | .setCode t =>
      [ .𝔹 (BE t.chainId.toNat)
      , .𝔹 (BE t.nonce.toNat)
      , .𝔹 (BE t.maxPriorityFeePerGas.toNat)
      , .𝔹 (BE t.maxFeePerGas.toNat)
      , .𝔹 (BE t.gasLimit.toNat)
      , recipient t.toBase
      , .𝔹 (BE t.value.toNat)
      , .𝔹 t.data
      , accessListTo𝕋 t.accessList
      , .𝕃 (t.authorizationList.map Authorization.to𝕋)
      ]

/-- The signature fields of `T`, which follow `unsignedFields`. -/
def Transaction.signatureFields : Transaction → List 𝕋
  | .legacy t => [.𝔹 (BE t.w.toNat), .𝔹 t.r, .𝔹 t.s]
  | .access t => [.𝔹 (BE t.yParity.toNat), .𝔹 t.r, .𝔹 t.s]
  | .dynamic t => [.𝔹 (BE t.yParity.toNat), .𝔹 t.r, .𝔹 t.s]
  | .blob t => [.𝔹 (BE t.yParity.toNat), .𝔹 t.r, .𝔹 t.s]
  | .setCode t => [.𝔹 (BE t.yParity.toNat), .𝔹 t.r, .𝔹 t.s]

/--
The encoding of `T`, in the transactions trie and, for a typed transaction,
in a block: the RLP of its fields, after its type for a typed transaction
(EIP-2718).
-/
def Transaction.encode (T : Transaction) : Option ByteArray := do
  let fields ← RLP (.𝕃 (T.unsignedFields ++ T.signatureFields))
  match T with
    | .legacy _ => pure fields
    | _ => pure (⟨#[T.type]⟩ ++ fields)

/--
`T` as an item of a block's transaction list: the list of its fields for a
legacy transaction, and the byte array of its encoding for a typed one.
-/
def Transaction.to𝕋 (T : Transaction) : Option 𝕋 :=
  match T with
    | .legacy _ => pure (.𝕃 (T.unsignedFields ++ T.signatureFields))
    | _ => .𝔹 <$> T.encode

def Transaction.toTriePair (t : ℕ × ByteArray) : Option (ByteArray × ByteArray) := do
  let rlpᵢ ← RLP (.𝔹 (BE t.1))
  pure (rlpᵢ, t.2)

def Transaction.computeTrieRoot (ts : Array ByteArray) : Option ByteArray := do
  Trie.root <$> Array.mapM Transaction.toTriePair ((Array.range ts.size).zip ts)

structure TransactionReceipt where
  type                     : UInt8     /- R_x -/
  statusCode               : Bool      /- R_z -/
  cumulativeGasUsedInBlock : ℕ         /- R_u -/
  bloomFilter              : ByteArray /- R_b -/
  logSeries                : LogSeries /- R_l -/
deriving BEq, Inhabited, Repr

def L_R : TransactionReceipt → 𝕋
  | ⟨_, statusCode, cumulativeGasUsedInBlock, bloomFilter, logSeries⟩ =>
  .𝕃
    [ if statusCode then .𝔹 (BE 1) else .𝔹 (BE 0)
    , .𝔹 (BE cumulativeGasUsedInBlock)
    , .𝔹 bloomFilter
    , logSeries.to𝕋
    ]

def TransactionReceipt.toTriePair (w : ℕ × ByteArray) : Option (ByteArray × ByteArray) := do
  let rlpᵢ ← RLP (.𝔹 (BE w.1))
  pure (rlpᵢ, w.2)

-- EIP-4895
def TransactionReceipt.computeTrieRoot (ws : Array ByteArray) : Option ByteArray := do
  Trie.root <$> Array.mapM TransactionReceipt.toTriePair ((Array.range ws.size).zip ws)

def TransactionReceipt.toTrieValue (r : TransactionReceipt) : ByteArray :=
  let rlp := Option.get! ∘ RLP ∘ L_R <| r
  if r.type = 0 then rlp else ⟨#[r.type]⟩ ++ rlp

end Ethereum
