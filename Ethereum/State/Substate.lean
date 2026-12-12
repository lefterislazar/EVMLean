import Std.Data.ExtTreeSet
import Ethereum.UInt256
import Ethereum.Wheels
import Ethereum.State.Account

namespace Ethereum

/--
Not important for reasoning about Substate, this is currently done to get some nice performance properties
of the `Std.ExtTreeSet`.

TODO - to reason about the model, we will be better off with `Finset` or some such -
without the requirement of ordering.

The current goal is to make sure that the model is executable and conformance-testable
before we make it easy to reason about.
-/
def Substate.storageKeysCmp : AccountAddress × UInt256 → AccountAddress × UInt256 → Ordering :=
  compareLex (compareOn Prod.fst) (compareOn Prod.snd)

instance : Std.TransCmp Substate.storageKeysCmp := inferInstanceAs (Std.TransCmp (compareLex _ _))

instance : Std.LawfulEqCmp Substate.storageKeysCmp where
  compare_self := by simp [Substate.storageKeysCmp, compareLex, compareOn, Std.ReflCmp.compare_self]
  eq_of_compare {a b} h := by
    simp only [Substate.storageKeysCmp, compareLex, compareOn, Ordering.then_eq_eq] at h
    exact Prod.ext (Std.LawfulEqCmp.eq_of_compare h.1) (Std.LawfulEqCmp.eq_of_compare h.2)

structure LogEntry where
  address : AccountAddress
  topics  : Array UInt256
  data    : ByteArray
deriving BEq, Inhabited, Repr

def LogEntry.to𝕋 : LogEntry → 𝕋
  | ⟨address, topics, data⟩ =>
    .𝕃
      [ .𝔹 address.toByteArray
      , .𝕃 <| topics.toList.map (.𝔹 ∘ UInt256.toByteArray)
      , .𝔹 data
      ]

abbrev LogSeries := Array LogEntry

def LogSeries.to𝕋 (logSeries : LogSeries) : 𝕋 :=
  .𝕃 (logSeries.toList.map LogEntry.to𝕋)

/--
The `Substate` `A`. Section 6.1.
- `selfDestructSet`    `Aₛ`
- `touchedAccounts`    `Aₜ`
- `refundBalance`      `Aᵣ`
- `accessedAccounts`   `Aₐ`
- `accessedStorageKey` `Aₖ`
- `logSeries`          `Aₗ`
- `createdAccounts`    addresses created during this transaction
-/
structure Substate where
  selfDestructSet     : Std.ExtTreeSet AccountAddress compare
  touchedAccounts     : Std.ExtTreeSet AccountAddress compare
  refundBalance       : UInt256
  accessedAccounts    : Std.ExtTreeSet AccountAddress compare
  accessedStorageKeys : Std.ExtTreeSet (AccountAddress × UInt256) Substate.storageKeysCmp
  logSeries           : LogSeries
  createdAccounts     : Std.ExtTreeSet AccountAddress compare
  deriving BEq, Inhabited, Repr

/--
  (63) `A0 ≡ (∅, (), ∅, 0, π, ∅)` for the original substate fields, where the
  precompile set `π` depends on the fork.
  `createdAccounts` starts empty.
-/
def A0 (fork : Fork) : Substate := { (default : Substate) with accessedAccounts := π fork }

-- See the Bloom filter function M
def bloomFilter (a : Array ByteArray) : ByteArray  :=
  let zeroes : ByteArray := ByteArray.zeroes 256
  a.foldl set3Bits zeroes
 where
  setBit (bytes256 : ByteArray) (bitIndex : ℕ) : ByteArray :=
    let byteIndex := 255 - bitIndex / 8
    let mask : UInt8 := .ofNat <| 1 <<< (bitIndex % 8)
    let newByte := bytes256[byteIndex]! ||| mask
    bytes256.set! byteIndex newByte
  bitIndices (x : ByteArray) : List ℕ :=
    let kec := KEC x
    let lowOrder11Bits := λ b ↦ b &&& (1<<<11 - 1)
    [ kec.readWithPadding 0 2
    , kec.readWithPadding 2 2
    , kec.readWithPadding 4 2
    ].map (lowOrder11Bits ∘ fromByteArrayBigEndian)
  set3Bits acc b := bitIndices b |>.foldl setBit acc

/-- The addresses and topics of the logs, which the bloom filter commits to. -/
def LogSeries.join (logSeries : LogSeries) : Array ByteArray :=
  Array.flatten <|
    logSeries.map
      λ ⟨a, as, _⟩ ↦ (as.map UInt256.toByteArray).push a.toByteArray

end Ethereum
