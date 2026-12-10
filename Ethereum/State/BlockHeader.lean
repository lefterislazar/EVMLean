import Ethereum.UInt256
import Ethereum.Wheels
import Ethereum.Fork

namespace Ethereum

/--
`BlockHeader`. `H_<x>`. Section 4.3.

`parentHash`    `p`
`ommersHash`    `o`
`beneficiary`   `c`
`stateRoot`     `r`
`transRoot`     `t`
`receiptRoot`   `e`
`logsBloom`     `b`
`difficulty`    `d` [deprecated]
`number`        `i`
`gasLimit`      `l`
`gasUsed`       `g`
`timestamp`     `s`
`extraData`     `x`
`chainId`       `n` 
`nonce`         `n` [deprecated]
`baseFeePerGas` `f`
`withdrawalsRoot` (EIP-4895)
`parentBeaconBlockRoot` (EIP-4788)
`requestsHash` (EIP-7685, Prague)
-/
structure BlockHeader where
  parentHash    : UInt256
  ommersHash    : UInt256
  beneficiary   : AccountAddress
  stateRoot     : UInt256
  transRoot     : ByteArray
  receiptRoot   : ByteArray
  logsBloom     : ByteArray
  -- Officially deprecated, but checked in `wrongDifficulty_Cancun`
  difficulty    : ℕ
  number        : ℕ
  gasLimit      : ℕ
  gasUsed       : ℕ
  timestamp     : ℕ
  extraData     : ByteArray
  nonce         : UInt64
  prevRandao    : UInt256
  baseFeePerGas : ℕ
  parentBeaconBlockRoot : ByteArray
  withdrawalsRoot : ByteArray
  blobGasUsed     : UInt64
  excessBlobGas   : UInt64
  /-- EIP-7685 commitment to the block's execution-layer requests. Present
      exactly on Prague and later headers. -/
  requestsHash    : Option ByteArray := none
deriving DecidableEq, Inhabited, Repr, BEq

def prettyDifference (h₁ h₂ : BlockHeader) : String := Id.run do
  let mut result := ""
  if h₁.parentHash != h₂.parentHash then result := result ++ "different parentHash\n"
  if h₁.ommersHash != h₂.ommersHash then result := result ++ "different ommersHash\n"
  if h₁.beneficiary != h₂.beneficiary then result := result ++ "different beneficiary\n"
  if h₁.stateRoot != h₂.stateRoot then result := result ++ "different stateRoot\n"
  if h₁.transRoot != h₂.transRoot then result := result ++ "different transRoot\n"
  if h₁.receiptRoot != h₂.receiptRoot then result := result ++ "different receiptRoot\n"
  if h₁.logsBloom != h₂.logsBloom then result := result ++ "different logsBloom\n"
  if h₁.difficulty != h₂.difficulty then result := result ++ "different difficulty\n"
  if h₁.number != h₂.number then result := result ++ "different number\n"
  if h₁.gasLimit != h₂.gasLimit then result := result ++ "different gasLimit\n"
  if h₁.gasUsed != h₂.gasUsed then result := result ++ "different gasUsed\n"
  if h₁.timestamp != h₂.timestamp then result := result ++ "different timestamp\n"
  if h₁.extraData != h₂.extraData then result := result ++ "different extraData\n"
  if h₁.nonce != h₂.nonce then result := result ++ "different nonce\n"
  if h₁.prevRandao != h₂.prevRandao then result := result ++ "different prevRandao\n"
  if h₁.baseFeePerGas != h₂.baseFeePerGas then result := result ++ "different baseFeePerGas\n"
  if h₁.parentBeaconBlockRoot != h₂.parentBeaconBlockRoot then result := result ++ "different parentBeaconBlockRoot\n"
  if h₁.withdrawalsRoot != h₂.withdrawalsRoot then result := result ++ "different withdrawalsRoot\n"
  if h₁.blobGasUsed != h₂.blobGasUsed then result := result ++ "different blobGasUsed\n"
  if h₁.excessBlobGas != h₂.excessBlobGas then result := result ++ "different excessBlobGas\n"
  if h₁.requestsHash != h₂.requestsHash then result := result ++ "different requestsHash\n"

  result

-- See https://eips.ethereum.org/EIPS/eip-4844#gas-accounting
/-
The accumulator can grow while `denominator * i ≤ numerator`, but `i` grows
with it; after that, the accumulator decreases until it reaches `0`.
-/
def fakeExponential0 (i output factor numerator denominator numeratorAccum : ℕ) : ℕ :=
  if numeratorAccum = 0 then
    output / denominator
  else
    let output := output + numeratorAccum
    let numeratorAccum' := (numeratorAccum * numerator) / (denominator * i)
    fakeExponential0 (i + 1) output factor numerator denominator numeratorAccum'
termination_by (numerator + 1 - denominator * i, numeratorAccum)
decreasing_by
  have hmono : denominator * i ≤ denominator * (i + 1) := Nat.mul_le_mul_left _ (by omega)
  by_cases hlt : numerator + 1 - denominator * (i + 1) < numerator + 1 - denominator * i
  · exact Prod.Lex.left _ _ hlt
  · have heq : numerator + 1 - denominator * (i + 1) = numerator + 1 - denominator * i := by
      omega
    rw [heq]
    apply Prod.Lex.right
    rcases Nat.eq_zero_or_pos denominator with hd | hd
    · simp [hd]; omega
    · have hstep : denominator * (i + 1) = denominator * i + denominator := Nat.mul_succ _ _
      have hnum : numerator < denominator * i := by omega
      apply Nat.div_lt_of_lt_mul
      calc numeratorAccum * numerator < numeratorAccum * (denominator * i) :=
            Nat.mul_lt_mul_of_pos_left hnum (by omega)
        _ = denominator * i * numeratorAccum := Nat.mul_comm _ _

def fakeExponential (factor numerator denominator : ℕ) : ℕ :=
  fakeExponential0 1 0 factor numerator denominator (factor * denominator)

def MIN_BASE_FEE_PER_BLOB_GAS := 1

/-- EIP-4844 blob base fee of a block with excess blob gas `excessBlobGas`, under the blob schedule of `fork`. -/
def blobGasPrice (fork : Fork) (excessBlobGas : ℕ) : ℕ :=
  fakeExponential
    MIN_BASE_FEE_PER_BLOB_GAS
    excessBlobGas
    fork.spec.blobSchedule.baseFeeUpdateFraction

/-- EIP-4844 blob base fee of a block, under the blob schedule of `fork`. -/
def BlockHeader.getBlobGasprice (fork : Fork) (h : BlockHeader) : ℕ :=
  blobGasPrice fork h.excessBlobGas.toNat

/-- EIP-7918 (Osaka): the cost of execution gas that bounds blob gas pricing. -/
def BLOB_BASE_COST : ℕ := 2 ^ 13

/--
The expected `excessBlobGas` of a block at `fork` whose parent is `parent`
(EIP-4844, EIP-7691). The schedule of the child's fork applies to the parent
as well, which handles the first block after a schedule change. From Osaka on,
EIP-7918 stops the excess from decreasing while blob gas is priced below the
reserve price `BLOB_BASE_COST * baseFee`.
-/
def calcExcessBlobGas (fork : Fork) (parent : BlockHeader) : UInt64 :=
  let schedule := fork.spec.blobSchedule
  let accumulated := parent.excessBlobGas.toNat + parent.blobGasUsed.toNat
  if accumulated < schedule.targetBlobGas then
    ⟨0⟩
  else if fork.spec.eip7918 ∧
      BLOB_BASE_COST * parent.baseFeePerGas >
        GAS_PER_BLOB * parent.getBlobGasprice fork then
    .ofNat <|
      parent.excessBlobGas.toNat +
        parent.blobGasUsed.toNat * (schedule.maxBlobs - schedule.targetBlobs) / schedule.maxBlobs
  else
    .ofNat <| accumulated - schedule.targetBlobGas

/--
The header as RLP, with the EIP-7685 `requestsHash` last when the header has
one.
-/
def BlockHeader.to𝕋 (h : BlockHeader) : 𝕋 :=
  .𝕃 <|
    [ .𝔹 h.parentHash.toByteArray
    , .𝔹 h.ommersHash.toByteArray
    , .𝔹 h.beneficiary.toByteArray
    , .𝔹 h.stateRoot.toByteArray
    , .𝔹 h.transRoot
    , .𝔹 h.receiptRoot
    , .𝔹 h.logsBloom
    , .𝔹 (BE h.difficulty)
    , .𝔹 (BE h.number)
    , .𝔹 (BE h.gasLimit)
    , .𝔹 (BE h.gasUsed)
    , .𝔹 (BE h.timestamp)
    , .𝔹 h.extraData
    , .𝔹 h.prevRandao.toByteArray
    , .𝔹 nonce
    , .𝔹 (BE h.baseFeePerGas)
    , .𝔹 h.withdrawalsRoot
    , .𝔹 (BE h.blobGasUsed.toNat)
    , .𝔹 (BE h.excessBlobGas.toNat)
    , .𝔹 h.parentBeaconBlockRoot
    ] ++ h.requestsHash.toList.map .𝔹
 where
  -- The nonce is 8 bytes.
  nonce : ByteArray :=
    let b := BE h.nonce.toNat
    ByteArray.zeroes (8 - b.size) ++ b

/--
The hash of the header, which identifies its block: the hash of its encoding,
which `encodable` says exists. It does for any header whose byte arrays are
shorter than 2⁶⁴ bytes, and for the header of every `Block`
(`Block.header_encodable`).
-/
def BlockHeader.hash (h : BlockHeader) (encodable : (RLP h.to𝕋).isSome) : UInt256 :=
  .ofNat (fromByteArrayBigEndian (KEC ((RLP h.to𝕋).get encodable)))

end Ethereum
