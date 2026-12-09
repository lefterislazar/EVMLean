import Ethereum.RLPDecode
import Ethereum.State.Block

/-!
# Decoding blocks

`deserializeBlock` accepts only well-formed blocks: canonical RLP (see
`deserializeRLP`) of the shape of a block, whose fields have the types of the
execution specs. A scalar has no leading zeros (zero is the empty byte array)
and fits its type, and a hash, address, bloom or nonce has its exact size.

Each parser comes with a proof that encoding what it parses gives back its
input, so a decoded block encodes back to the bytes it was decoded from:
`deserializeBlock` proves that the size of the input is the size of the
block's encoding without encoding the block again.
-/

namespace Ethereum

theorem Except.bind_ok_iff {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem Except.pure_ok_iff {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem Except.pure_ok_iff' {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ b = a := by
  simp [pure, Except.pure, eq_comm]

theorem Except.throw_ok_iff {ε α : Type} {e : ε} {b : α} :
    (throw e : Except ε α) = .ok b ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw]

theorem Except.map_ok_iff {ε α β : Type} {f : α → β} {x : Except ε α} {b : β} :
    f <$> x = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]

/-! ## Fields -/

/-- The scalar `b`: an integer without leading zeros, below `bound`. Throws `e` otherwise. -/
def validateScalar (b : ByteArray) (bound : ℕ) (e : EVM.Exception) : Except EVM.Exception ℕ :=
  if b[0]? = some 0 ∨ bound ≤ fromByteArrayBigEndian b then throw e
  else pure (fromByteArrayBigEndian b)

/-- The scalar `b`, of any size, without leading zeros. Throws `e` otherwise. -/
def validateNat (b : ByteArray) (e : EVM.Exception) : Except EVM.Exception ℕ :=
  if b[0]? = some 0 then throw e else pure (fromByteArrayBigEndian b)

/-- The scalar `b` below `bound`, as a `UInt256`. -/
def validateUInt256Below (b : ByteArray) (bound : ℕ) (e : EVM.Exception) :
    Except EVM.Exception UInt256 :=
  UInt256.ofNat <$> validateScalar b (min bound UInt256.size) e

def validateUInt256 (b : ByteArray) (e : EVM.Exception) : Except EVM.Exception UInt256 :=
  validateUInt256Below b UInt256.size e

def validateUInt64 (b : ByteArray) (e : EVM.Exception) : Except EVM.Exception UInt64 :=
  UInt64.ofNat <$> validateScalar b UInt64.size e

/-- The byte array `b` of exactly `size` bytes. Throws `e` otherwise. -/
def validateBytes (b : ByteArray) (size : ℕ) (e : EVM.Exception) : Except EVM.Exception ByteArray :=
  if b.size = size then pure b else throw e

/-- The 32-byte hash `b`. -/
def validateHash (b : ByteArray) (e : EVM.Exception) : Except EVM.Exception UInt256 :=
  if b.size = 32 then pure (.ofNat (fromByteArrayBigEndian b)) else throw e

def validateAccountAddress (a : ByteArray) (e : EVM.Exception) :
    Except EVM.Exception AccountAddress :=
  if a.size = 20 then pure (AccountAddress.ofNat (fromByteArrayBigEndian a)) else throw e

/-- The recipient `t` of a transaction: an address, or empty for a contract creation. -/
def validateRecipient (t : ByteArray) (e : EVM.Exception) :
    Except EVM.Exception (Option AccountAddress) :=
  if t.isEmpty then pure none else some <$> validateAccountAddress t e

/-! ### What the validators accept -/

section

variable {b : ByteArray} {e : EVM.Exception}

@[simp] theorem validateScalar_ok {bound n : ℕ} :
    validateScalar b bound e = .ok n ↔
      b[0]? ≠ some 0 ∧ fromByteArrayBigEndian b < bound ∧ fromByteArrayBigEndian b = n := by
  unfold validateScalar
  by_cases h : b[0]? = some 0 ∨ bound ≤ fromByteArrayBigEndian b
  · rw [if_pos h, Except.throw_ok_iff, false_iff]
    rintro ⟨h₁, h₂, -⟩
    rcases h with h | h
    · exact h₁ h
    · omega
  · rw [if_neg h, Except.pure_ok_iff]
    simp only [not_or, not_le] at h
    exact ⟨λ h' ↦ ⟨h.1, h.2, h'⟩, λ h' ↦ h'.2.2⟩

@[simp] theorem validateNat_ok {n : ℕ} :
    validateNat b e = .ok n ↔ b[0]? ≠ some 0 ∧ fromByteArrayBigEndian b = n := by
  unfold validateNat
  by_cases h : b[0]? = some 0
  · rw [if_pos h, Except.throw_ok_iff, false_iff]
    exact λ h' ↦ h'.1 h
  · rw [if_neg h, Except.pure_ok_iff]
    exact ⟨λ h' ↦ ⟨h, h'⟩, λ h' ↦ h'.2⟩

@[simp] theorem validateUInt256Below_ok {bound : ℕ} {x : UInt256} :
    validateUInt256Below b bound e = .ok x ↔
      b[0]? ≠ some 0 ∧ fromByteArrayBigEndian b < bound ∧ fromByteArrayBigEndian b < UInt256.size
        ∧ UInt256.ofNat (fromByteArrayBigEndian b) = x := by
  simp [validateUInt256Below, Except.map_ok_iff, and_assoc]

@[simp] theorem validateUInt256_ok {x : UInt256} :
    validateUInt256 b e = .ok x ↔
      b[0]? ≠ some 0 ∧ fromByteArrayBigEndian b < UInt256.size
        ∧ UInt256.ofNat (fromByteArrayBigEndian b) = x := by
  simp [validateUInt256]

@[simp] theorem validateUInt64_ok {x : UInt64} :
    validateUInt64 b e = .ok x ↔
      b[0]? ≠ some 0 ∧ fromByteArrayBigEndian b < UInt64.size
        ∧ UInt64.ofNat (fromByteArrayBigEndian b) = x := by
  simp [validateUInt64, Except.map_ok_iff, and_assoc]

@[simp] theorem validateBytes_ok {n : ℕ} {x : ByteArray} :
    validateBytes b n e = .ok x ↔ b.size = n ∧ b = x := by
  unfold validateBytes
  by_cases h : b.size = n
  · rw [if_pos h, Except.pure_ok_iff]; simp [h]
  · rw [if_neg h, Except.throw_ok_iff]; simp [h]

@[simp] theorem validateHash_ok {x : UInt256} :
    validateHash b e = .ok x ↔ b.size = 32 ∧ UInt256.ofNat (fromByteArrayBigEndian b) = x := by
  unfold validateHash
  by_cases h : b.size = 32
  · rw [if_pos h, Except.pure_ok_iff]; simp [h]
  · rw [if_neg h, Except.throw_ok_iff]; simp [h]

@[simp] theorem validateAccountAddress_ok {x : AccountAddress} :
    validateAccountAddress b e = .ok x ↔
      b.size = 20 ∧ AccountAddress.ofNat (fromByteArrayBigEndian b) = x := by
  unfold validateAccountAddress
  by_cases h : b.size = 20
  · rw [if_pos h, Except.pure_ok_iff]; simp [h]
  · rw [if_neg h, Except.throw_ok_iff]; simp [h]

theorem _root_.ByteArray.isEmpty_iff {t : ByteArray} : t.isEmpty = true ↔ t = .empty := by
  constructor
  · intro h
    apply ByteArray.eq_of_toList_eq
    simp only [ByteArray.isEmpty, beq_iff_eq] at h
    simp [List.eq_nil_of_length_eq_zero (by simpa using h : t.data.toList.length = 0)]
  · rintro rfl; rfl

@[simp] theorem validateRecipient_ok {x : Option AccountAddress} :
    validateRecipient b e = .ok x ↔
      (b = .empty ∧ x = none)
        ∨ (b.size = 20 ∧ x = some (AccountAddress.ofNat (fromByteArrayBigEndian b))) := by
  unfold validateRecipient
  by_cases h : b.isEmpty = true
  · rw [if_pos h, Except.pure_ok_iff]
    have h' := ByteArray.isEmpty_iff.mp h
    subst h'
    simp [eq_comm]
  · rw [if_neg h, Except.map_ok_iff]
    have : b ≠ .empty := λ h' ↦ h (ByteArray.isEmpty_iff.mpr h')
    simp [this, eq_comm]

end

/-! ### Encoding what the validators accept -/

theorem UInt256.toNat_ofNat_fromByteArrayBigEndian {b : ByteArray} (h : b.size = 32) :
    (UInt256.ofNat (fromByteArrayBigEndian b)).toNat = fromByteArrayBigEndian b :=
  UInt256.toNat_ofNat_of_lt (by
    have := fromByteArrayBigEndian_lt_pow b; rw [h] at this; exact this)

@[simp] theorem UInt256.toByteArray_ofNat_fromByteArrayBigEndian {b : ByteArray} (h : b.size = 32) :
    (UInt256.ofNat (fromByteArrayBigEndian b)).toByteArray = b := by
  unfold UInt256.toByteArray
  rw [UInt256.toNat_ofNat_fromByteArrayBigEndian h]
  exact pad_BE_fromByteArrayBigEndian h

@[simp] theorem AccountAddress.toByteArray_ofNat_fromByteArrayBigEndian {b : ByteArray}
    (h : b.size = 20) : (AccountAddress.ofNat (fromByteArrayBigEndian b)).toByteArray = b := by
  unfold AccountAddress.toByteArray AccountAddress.ofNat
  have hlt : fromByteArrayBigEndian b < AccountAddress.size := by
    have := fromByteArrayBigEndian_lt_pow b; rw [h] at this; exact this
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
  exact pad_BE_fromByteArrayBigEndian h

@[simp] theorem BE_toNat_UInt256_ofNat {n : ℕ} (h : n < UInt256.size) :
    BE (UInt256.ofNat n).toNat = BE n := by
  rw [UInt256.toNat_ofNat_of_lt h]

@[simp] theorem BE_toNat_UInt64_ofNat {n : ℕ} (h : n < UInt64.size) :
    BE (UInt64.ofNat n).toNat = BE n := by
  rw [UInt64.toNat_ofNat_of_lt' h]

attribute [simp] BE_fromByteArrayBigEndian

@[simp] theorem UInt64.pad_BE_toNat_ofNat {b : ByteArray} (h : b.size = 8) :
    ByteArray.zeroes (8 - (BE (UInt64.ofNat (fromByteArrayBigEndian b)).toNat).size)
      ++ BE (UInt64.ofNat (fromByteArrayBigEndian b)).toNat = b := by
  have hlt : fromByteArrayBigEndian b < UInt64.size := by
    have := fromByteArrayBigEndian_lt_pow b; rw [h] at this; exact this
  rw [UInt64.toNat_ofNat_of_lt' hlt]
  exact pad_BE_fromByteArrayBigEndian h

/-! ## Parsers -/

/-- A block whose RLP is not of the shape of a block, or whose fields do not have their types. -/
def malformed : EVM.Exception := .BlockException .RLP_STRUCTURES_ENCODING

def parseWithdrawal : 𝕋 → Except EVM.Exception Withdrawal
  | .𝕃 [.𝔹 index, .𝔹 validatorIndex, .𝔹 address, .𝔹 amount] => do
    pure
      { index := ← validateUInt64 index (.BlockException .RLP_INVALID_FIELD_OVERFLOW_64)
        validatorIndex :=
          ← validateUInt64 validatorIndex (.BlockException .RLP_INVALID_FIELD_OVERFLOW_64)
        address := ← validateAccountAddress address (.BlockException .RLP_INVALID_ADDRESS)
        amount := ← validateUInt64 amount (.BlockException .RLP_INVALID_FIELD_OVERFLOW_64)
      }
  | _ => throw malformed

/-- The simp set that shows that what a parser accepts encodes back to its input. -/
macro "parse_inv" h:ident : tactic => `(tactic| (
  simp only [Except.bind_ok_iff, Except.pure_ok_iff', Except.throw_ok_iff, Except.map_ok_iff,
    validateScalar_ok, validateNat_ok, validateUInt256Below_ok, validateUInt256_ok,
    validateUInt64_ok, validateBytes_ok, validateHash_ok, validateAccountAddress_ok,
    validateRecipient_ok, exists_eq_right, exists_eq_left, exists_eq_left', and_assoc,
    exists_and_left, exists_and_right, exists_eq_right_right] at $h:ident
  casesm* _ ∧ _, ∃ _, _
  subst_vars))

theorem parseWithdrawal_inv {t : 𝕋} {w : Withdrawal} (h : parseWithdrawal t = .ok w) :
    w.to𝕋 = t := by
  unfold parseWithdrawal at h
  split at h
  · parse_inv h
    simp_all [Withdrawal.to𝕋, Nat.mod_eq_of_lt]
  · simp [Except.throw_ok_iff] at h

/-- What `mapM f` accepts encodes back to its input, when what `f` accepts does. -/
theorem mapM_inv {β : Type} {f : 𝕋 → Except EVM.Exception β} {g : β → 𝕋}
    (hf : ∀ {t b}, f t = .ok b → g b = t) :
    ∀ {l : List 𝕋} {l' : List β}, l.mapM f = .ok l' → l'.map g = l
  | [], l', h => by
    simp only [List.mapM_nil, Except.pure_ok_iff'] at h; subst h; rfl
  | t :: ts, l', h => by
    simp only [List.mapM_cons, Except.bind_ok_iff, Except.pure_ok_iff'] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    simp [hf hb, mapM_inv hf hbs]

/-- `mapM_inv` for an encoding that may fail. -/
theorem mapM_inv' {β : Type} {f : 𝕋 → Except EVM.Exception β} {g : β → Option 𝕋}
    (hf : ∀ {t b}, f t = .ok b → g b = some t) :
    ∀ {l : List 𝕋} {l' : List β}, l.mapM f = .ok l' → l'.mapM g = some l
  | [], l', h => by
    simp only [List.mapM_nil, Except.pure_ok_iff'] at h; subst h; rfl
  | t :: ts, l', h => by
    simp only [List.mapM_cons, Except.bind_ok_iff, Except.pure_ok_iff'] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    simp [hf hb, mapM_inv' hf hbs]

def parseStorageKey : 𝕋 → Except EVM.Exception UInt256
  | .𝔹 key => validateHash key malformed
  | .𝕃 _ => throw malformed

theorem parseStorageKey_inv {t : 𝕋} {k : UInt256} (h : parseStorageKey t = .ok k) :
    (𝕋.𝔹 ∘ UInt256.toByteArray) k = t := by
  unfold parseStorageKey at h
  split at h
  · parse_inv h
    simp_all
  · simp [Except.throw_ok_iff] at h

def parseAccessListEntry : 𝕋 → Except EVM.Exception (AccountAddress × Array UInt256)
  | .𝕃 [.𝔹 address, .𝕃 storageKeys] => do
    let storageKeys ← storageKeys.mapM parseStorageKey
    let address ← validateAccountAddress address (.BlockException .RLP_INVALID_ADDRESS)
    pure (address, Array.mk storageKeys)
  | _ => throw malformed

theorem parseAccessListEntry_inv {t : 𝕋} {a : AccountAddress × Array UInt256}
    (h : parseAccessListEntry t = .ok a) : accessEntryTo𝕋 a = t := by
  unfold parseAccessListEntry at h
  split at h
  · parse_inv h
    have hk := mapM_inv parseStorageKey_inv ‹List.mapM parseStorageKey _ = _›
    simp_all [accessEntryTo𝕋]
  · simp [Except.throw_ok_iff] at h

def parseBlobVersionedHash : 𝕋 → Except EVM.Exception ByteArray
  | .𝔹 hash => validateBytes hash 32 malformed
  | .𝕃 _ => throw malformed

theorem parseBlobVersionedHash_inv {t : 𝕋} {x : ByteArray} (h : parseBlobVersionedHash t = .ok x) :
    𝕋.𝔹 x = t := by
  unfold parseBlobVersionedHash at h
  split at h
  · parse_inv h; rfl
  · simp [Except.throw_ok_iff] at h

def parseAuthorization : 𝕋 → Except EVM.Exception Authorization
  | .𝕃 [.𝔹 chainId, .𝔹 address, .𝔹 nonce, .𝔹 yParity, .𝔹 r, .𝔹 s] => do
    let e : EVM.Exception := .TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT
    let chainId ← validateUInt256 chainId e
    let address ← validateAccountAddress address e
    -- The authorization nonce is a `uint64` and `yParity` a `uint8`.
    let nonce ← validateUInt256Below nonce UInt64.size e
    let yParity ← validateUInt256Below yParity (2 ^ 8) e
    -- The signature values are 256-bit scalars, which the model keeps as bytes.
    let _ ← validateUInt256 r e
    let _ ← validateUInt256 s e
    pure { chainId, address, nonce, yParity, r, s }
  | _ => throw <| .TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT

theorem parseAuthorization_inv {t : 𝕋} {a : Authorization} (h : parseAuthorization t = .ok a) :
    a.to𝕋 = t := by
  unfold parseAuthorization at h
  split at h
  · parse_inv h
    simp_all [Authorization.to𝕋]
  · simp [Except.throw_ok_iff] at h

/--
The fields that every transaction type has. The execution specs do not bound
the gas limit; the model holds it in 256 bits.
-/
def parseBase
    (nonce : ByteArray) (nonceBound : ℕ) (gasLimit recipient value data r s : ByteArray) :
    Except EVM.Exception Transaction.Base := do
  -- The signature values are 256-bit scalars, which the model keeps as bytes.
  let _ ← validateUInt256 r malformed
  let _ ← validateUInt256 s malformed
  let nonce ← validateUInt256Below nonce nonceBound malformed
  let gasLimit ← validateUInt256 gasLimit malformed
  let recipient ← validateRecipient recipient (.BlockException .RLP_INVALID_ADDRESS)
  let value ← validateUInt256 value (.TransactionException .RLP_INVALID_VALUE)
  pure { nonce, gasLimit, recipient, value, r, s, data }

theorem parseBase_inv {nonce : ByteArray} {nonceBound : ℕ} {gasLimit recipient value data r s : ByteArray}
    {base : Transaction.Base} (h : parseBase nonce nonceBound gasLimit recipient value data r s = .ok base) :
    BE base.nonce.toNat = nonce ∧ BE base.gasLimit.toNat = gasLimit
      ∧ base.recipient.option .empty AccountAddress.toByteArray = recipient
      ∧ BE base.value.toNat = value ∧ base.data = data ∧ base.r = r ∧ base.s = s := by
  unfold parseBase at h
  parse_inv h
  casesm* _ ∨ _ <;> casesm* _ ∧ _ <;> subst_vars <;> simp_all [Option.option]

/-- The fields of the transaction types with an access list (EIP-2930). -/
def parseWithAccessList (chainId : ByteArray) (accessList : List 𝕋) (y : ByteArray) :
    Except EVM.Exception Transaction.WithAccessList := do
  let chainId ← validateUInt256Below chainId UInt64.size malformed
  let accessList ← accessList.mapM parseAccessListEntry
  let yParity ← validateUInt256 y malformed
  pure { chainId, accessList, yParity }

theorem parseWithAccessList_inv {chainId : ByteArray} {accessList : List 𝕋} {y : ByteArray}
    {w : Transaction.WithAccessList} (h : parseWithAccessList chainId accessList y = .ok w) :
    BE w.chainId.toNat = chainId ∧ accessListTo𝕋 w.accessList = .𝕃 accessList
      ∧ BE w.yParity.toNat = y := by
  unfold parseWithAccessList at h
  parse_inv h
  have hl := mapM_inv parseAccessListEntry_inv ‹List.mapM parseAccessListEntry _ = _›
  simp_all [accessListTo𝕋]

/--
A typed transaction whose type is the first byte of `typed` and whose fields
are what the rest of `typed` decodes to is `typed` as an item of a block.
-/
theorem Transaction.to𝕋_typed {T : Transaction} {typed : ByteArray} {fields : List 𝕋}
    (hT : T.type ≠ 0) (h₀ : typed[0]? = some T.type)
    (hfields : T.unsignedFields ++ T.signatureFields = fields)
    (hd : deserializeRLP (typed.extract 1 typed.size) = some (.𝕃 fields)) :
    T.to𝕋 = some (.𝔹 typed) := by
  have henc : RLP (.𝕃 fields) = some (typed.extract 1 typed.size) := deserializeRLP_roundtrip hd
  have hsize : 1 ≤ typed.size := by
    rw [ByteArray.getElem?_eq_toList] at h₀
    have := (List.getElem?_eq_some_iff.mp h₀).1
    simpa using this
  have hbytes : ByteArray.mk #[T.type] ++ typed.extract 1 typed.size = typed := by
    have : ByteArray.mk #[T.type] = [T.type].toByteArray := by
      apply ByteArray.eq_of_toList_eq; simp
    rw [this, RLPDecode.head_append h₀ hsize, ByteArray.extract_zero_size]
  cases T with
  | legacy t => exact absurd rfl hT
  | _ t =>
    simp only [Transaction.to𝕋, Transaction.encode, hfields, henc, Option.bind_eq_bind,
      Option.bind_some, Option.map_eq_map, hbytes]
    rfl

def parseTransaction : 𝕋 → Except EVM.Exception Transaction
  | .𝔹 typed =>
    match (typed[0]? : Option UInt8), deserializeRLP (typed.extract 1 typed.size) with
    | some 4, some -- Type 4 transactions (EIP-7702)
      (.𝕃
        [ .𝔹 chainId, .𝔹 nonce, .𝔹 maxPriorityFeePerGas, .𝔹 maxFeePerGas, .𝔹 gasLimit
        , .𝔹 recipient, .𝔹 value, .𝔹 p, .𝕃 accessList, .𝕃 authorizationList
        , .𝔹 y, .𝔹 r, .𝔹 s ]) => do
      let base ← parseBase nonce UInt64.size gasLimit recipient value p r s
      let withAccessList ← parseWithAccessList chainId accessList y
      let maxFeePerGas ← validateUInt256 maxFeePerGas malformed
      let maxPriorityFeePerGas ← validateUInt256 maxPriorityFeePerGas malformed
      let authorizationList ← authorizationList.mapM parseAuthorization
      pure <| .setCode
        ⟨⟨base, withAccessList, maxFeePerGas, maxPriorityFeePerGas⟩, authorizationList⟩
    | some 3, some -- Type 3 transactions (EIP-4844)
      (.𝕃
        [ .𝔹 chainId, .𝔹 nonce, .𝔹 maxPriorityFeePerGas, .𝔹 maxFeePerGas, .𝔹 gasLimit
        , .𝔹 recipient, .𝔹 value, .𝔹 p, .𝕃 accessList, .𝔹 maxFeePerBlobGas
        , .𝕃 blobVersionedHashes, .𝔹 y, .𝔹 r, .𝔹 s ]) => do
      let base ← parseBase nonce UInt256.size gasLimit recipient value p r s
      let withAccessList ← parseWithAccessList chainId accessList y
      let maxFeePerGas ← validateUInt256 maxFeePerGas malformed
      let maxPriorityFeePerGas ← validateUInt256 maxPriorityFeePerGas malformed
      let maxFeePerBlobGas ← validateUInt256 maxFeePerBlobGas malformed
      let blobVersionedHashes ← blobVersionedHashes.mapM parseBlobVersionedHash
      pure <| .blob
        ⟨⟨base, withAccessList, maxFeePerGas, maxPriorityFeePerGas⟩, maxFeePerBlobGas,
          blobVersionedHashes⟩
    | some 2, some -- Type 2 transactions (EIP-1559)
      (.𝕃
        [ .𝔹 chainId, .𝔹 nonce, .𝔹 maxPriorityFeePerGas, .𝔹 maxFeePerGas, .𝔹 gasLimit
        , .𝔹 recipient, .𝔹 value, .𝔹 p, .𝕃 accessList, .𝔹 y, .𝔹 r, .𝔹 s ]) => do
      let base ← parseBase nonce UInt256.size gasLimit recipient value p r s
      let withAccessList ← parseWithAccessList chainId accessList y
      let maxFeePerGas ← validateUInt256 maxFeePerGas malformed
      let maxPriorityFeePerGas ← validateUInt256 maxPriorityFeePerGas malformed
      pure <| .dynamic ⟨base, withAccessList, maxFeePerGas, maxPriorityFeePerGas⟩
    | some 1, some -- Type 1 transactions (EIP-2930)
      (.𝕃
        [ .𝔹 chainId, .𝔹 nonce, .𝔹 gasPrice, .𝔹 gasLimit, .𝔹 recipient, .𝔹 value, .𝔹 p
        , .𝕃 accessList, .𝔹 y, .𝔹 r, .𝔹 s ]) => do
      let base ← parseBase nonce UInt256.size gasLimit recipient value p r s
      let withAccessList ← parseWithAccessList chainId accessList y
      let gasPrice ← validateUInt256 gasPrice malformed
      pure <| .access ⟨base, withAccessList, ⟨gasPrice⟩⟩
    | _, _ => throw malformed
  | .𝕃
    [ .𝔹 nonce, .𝔹 gasPrice, .𝔹 gasLimit, .𝔹 recipient, .𝔹 value, .𝔹 p, .𝔹 w, .𝔹 r
    , .𝔹 s ] => do
    let base ← parseBase nonce UInt256.size gasLimit recipient value p r s
    let gasPrice ← validateUInt256 gasPrice malformed
    let w ← validateUInt256 w malformed
    pure <| .legacy ⟨base, ⟨gasPrice⟩, w⟩
  | _ => throw malformed

theorem parseTransaction_inv {t : 𝕋} {T : Transaction} (h : parseTransaction t = .ok T) :
    T.to𝕋 = some t := by
  unfold parseTransaction at h
  split at h
  · rename_i typed
    split at h
    all_goals try (simp [Except.throw_ok_iff] at h; done)
    all_goals
      rename_i h₀ hd
      parse_inv h
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := parseBase_inv ‹parseBase _ _ _ _ _ _ _ _ = _›
      obtain ⟨h₈, h₉, h₁₀⟩ := parseWithAccessList_inv ‹parseWithAccessList _ _ _ = _›
      apply Transaction.to𝕋_typed (by simp [Transaction.type]) h₀ _ hd
    · have := mapM_inv parseAuthorization_inv ‹List.mapM parseAuthorization _ = _›
      simp_all [Transaction.unsignedFields, Transaction.signatureFields]
    · have := mapM_inv parseBlobVersionedHash_inv ‹List.mapM parseBlobVersionedHash _ = _›
      simp_all [Transaction.unsignedFields, Transaction.signatureFields]
    · simp_all [Transaction.unsignedFields, Transaction.signatureFields]
    · simp_all [Transaction.unsignedFields, Transaction.signatureFields]
  · parse_inv h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := parseBase_inv ‹parseBase _ _ _ _ _ _ _ _ = _›
    simp_all [Transaction.to𝕋, Transaction.unsignedFields, Transaction.signatureFields]
  · simp [Except.throw_ok_iff] at h

/-- The EIP-7685 `requestsHash` of a header: none before Prague. -/
def parseRequestsHash : List 𝕋 → Except EVM.Exception (Option ByteArray)
  | [] => pure none
  | [.𝔹 requestsHash] => some <$> validateBytes requestsHash 32 malformed
  | _ => throw malformed

theorem parseRequestsHash_inv {l : List 𝕋} {r : Option ByteArray}
    (h : parseRequestsHash l = .ok r) : r.toList.map 𝕋.𝔹 = l := by
  unfold parseRequestsHash at h
  split at h
  · simp only [Except.pure_ok_iff'] at h; subst h; rfl
  · parse_inv h; rfl
  · simp [Except.throw_ok_iff] at h

/--
A header of Cancun (20 fields) or of Prague and later (21 fields, with the
EIP-7685 `requestsHash`). Whether the fields match the block's fork is
checked with the block (`validateHeader`).
-/
def parseHeader : 𝕋 → Except EVM.Exception BlockHeader
  | .𝕃
    ( .𝔹 parentHash :: .𝔹 ommersHash :: .𝔹 coinbase :: .𝔹 stateRoot :: .𝔹 transactionsRoot
    :: .𝔹 receiptsRoot :: .𝔹 bloom :: .𝔹 difficulty :: .𝔹 number :: .𝔹 gasLimit :: .𝔹 gasUsed
    :: .𝔹 timestamp :: .𝔹 extraData :: .𝔹 prevRandao :: .𝔹 nonce :: .𝔹 baseFeePerGas
    :: .𝔹 withdrawalsRoot :: .𝔹 blobGasUsed :: .𝔹 excessBlobGas :: .𝔹 parentBeaconBlockRoot
    :: rest ) => do
    let requestsHash ← parseRequestsHash rest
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

theorem parseHeader_inv {t : 𝕋} {header : BlockHeader} (h : parseHeader t = .ok header) :
    header.to𝕋 = t := by
  unfold parseHeader at h
  split at h
  · parse_inv h
    have := parseRequestsHash_inv ‹parseRequestsHash _ = _›
    simp_all [-UInt64.toNat_ofNat', BlockHeader.to𝕋, BlockHeader.to𝕋.nonce]
  · simp [Except.throw_ok_iff] at h

/-! ## Blocks -/

/-- A decoded block encodes back to the bytes it was decoded from. -/
theorem encodeBlock_of_parse {rlp : ByteArray} {header : 𝕋} {ts os ws : List 𝕋}
    {h : BlockHeader} {txs : List Transaction} {oms : List BlockHeader} {wds : List Withdrawal}
    (hd : deserializeRLP rlp = some (.𝕃 [header, .𝕃 ts, .𝕃 os, .𝕃 ws]))
    (hh : parseHeader header = .ok h) (ht : ts.mapM parseTransaction = .ok txs)
    (ho : os.mapM parseHeader = .ok oms) (hw : ws.mapM parseWithdrawal = .ok wds) :
    encodeBlock h txs.toArray oms.toArray wds.toArray = some rlp := by
  have henc := deserializeRLP_roundtrip hd
  simp only [encodeBlock, mapM_inv' parseTransaction_inv ht,
    Option.bind_eq_bind, Option.bind_some, parseHeader_inv hh, mapM_inv parseHeader_inv ho,
    mapM_inv parseWithdrawal_inv hw]
  exact henc

/--
Decodes the block `rlp`. Decoding inverts encoding (`encodeBlock_of_parse`),
so `rlp.size` is the size of the block's encoding.
-/
def deserializeBlock (rlp : ByteArray) : Except EVM.Exception Block :=
  match hd : deserializeRLP rlp with
  | some (.𝕃 [header, .𝕃 ts, .𝕃 os, .𝕃 ws]) =>
    match hh : parseHeader header with
    | .error e => .error e
    | .ok h =>
    match ht : ts.mapM parseTransaction with
    | .error e => .error e
    | .ok txs =>
    match ho : os.mapM parseHeader with
    | .error e => .error e
    | .ok oms =>
    match hw : ws.mapM parseWithdrawal with
    | .error e => .error e
    | .ok wds =>
      .ok
        { header := h
          transactions := txs.toArray
          ommers := oms.toArray
          withdrawals := wds.toArray
          size := rlp.size
          size_eq := by rw [encodeBlock_of_parse hd hh ht ho hw]; rfl
        }
  | _ => .error malformed

end Ethereum
