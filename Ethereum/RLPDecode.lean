import Ethereum.Wheels

/-!
# RLP decoding

`deserializeRLP` decodes the canonical RLP encoding of a tree, and
`deserializeRLP_roundtrip` proves that `RLP` encodes the tree back to the same
bytes. Only the outputs of `RLP` decode: a single byte below `0x80` encodes
itself, a length below 56 is in the short form, a long-form length has no
leading zeros, and the input is exactly one item.

The decoder is total: it recurses on the size of its input.
-/

/-! ## Bytes -/

namespace ByteArray

theorem getElem?_eq_toList (b : ByteArray) (i : ℕ) : b[i]? = b.data.toList[i]? := by
  by_cases h : i < b.size
  · rw [getElem?_pos b i h, ByteArray.getElem_eq_getElem_data]; simp [h]
  · rw [getElem?_neg b i h]; simp; simpa using h

theorem get!_eq_toList (b : ByteArray) (i : ℕ) (h : i < b.size) :
    b.get! i = b.data.toList[i]'(by simpa using h) := by
  simp [ByteArray.get!, h]

theorem get!_of_toList_eq_cons {x : ByteArray} {a : UInt8} {l : List UInt8}
    (h : x.data.toList = a :: l) : x.get! 0 = a := by
  have hs : 0 < x.size := by
    have := congrArg List.length h; simp only [Array.length_toList, List.length_cons] at this
    show 0 < x.data.size; omega
  rw [get!_eq_toList x 0 hs]
  simp [h]

theorem toList_loop_eq (b : ByteArray) (i : ℕ) (r : List UInt8) :
    toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  unfold toList.loop
  split
  · rename_i h
    rw [toList_loop_eq b (i + 1)]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    congr 1
    have hd := List.drop_eq_getElem_cons (by simpa using h : i < b.data.toList.length)
    rw [hd, get!_eq_toList b i h]
  · rename_i h
    simp [List.drop_eq_nil_of_le (show b.data.toList.length ≤ i by
      rw [Array.length_toList]; exact Nat.le_of_not_lt h)]
termination_by b.size - i

theorem toList_eq_data_toList (b : ByteArray) : b.toList = b.data.toList := by
  simp [ByteArray.toList, toList_loop_eq]

theorem eq_of_toList_eq {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

@[simp] theorem toList_extract (b : ByteArray) (i j : ℕ) :
    (b.extract i j).data.toList = (b.data.toList.drop i).take (j - i) := by
  rw [ByteArray.data_extract, Array.toList_extract]

@[simp] theorem toList_zeroes (n : ℕ) : (ByteArray.zeroes n).data.toList = List.replicate n 0 := by
  unfold ByteArray.zeroes; exact Array.toList_replicate

@[simp] theorem length_toList (b : ByteArray) : b.data.toList.length = b.size :=
  Array.length_toList

end ByteArray

namespace Ethereum

/--
Little-endian bytes decode and encode back to themselves, up to trailing
zeros: the encoding drops them, and padding restores them.
-/
theorem toBytes'_fromBytes'_pad (l : List UInt8) :
    toBytes' (fromBytes' l) ++ List.replicate (l.length - (toBytes' (fromBytes' l)).length) 0 = l := by
  induction l with
  | nil => simp [fromBytes', toBytes']
  | cons b bs ih =>
    by_cases h : b.toNat + 2 ^ 8 * fromBytes' bs = 0
    · have hb : b = 0 := UInt8.toNat_inj.mp (by simp; omega)
      have hbs : fromBytes' bs = 0 := by omega
      simp only [fromBytes', UInt8.toFin_val, h] at ih ⊢
      rw [hbs] at ih
      simp only [toBytes', List.length_nil, Nat.sub_zero, List.nil_append] at ih ⊢
      rw [hb, List.length_cons, List.replicate_succ, ih]
    · obtain ⟨n, hn⟩ : ∃ n, b.toNat + 2 ^ 8 * fromBytes' bs = n + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_ne_zero h).symm⟩
      simp only [fromBytes', UInt8.toFin_val, hn]
      unfold toBytes'
      have hb := UInt8.toNat_lt b
      have hmod : (n + 1) % UInt8.size = b.toNat := by
        rw [← hn]; simp only [UInt8.size]; omega
      have hdiv : (n + 1) / UInt8.size = fromBytes' bs := by
        rw [← hn]; simp only [UInt8.size]; omega
      simp only [hdiv, List.length_cons, List.cons_append, Nat.add_sub_add_right]
      congr 1
      apply UInt8.toNat_inj.mp; simp; exact hmod

/-- Canonical little-endian bytes, without trailing zeros, encode back to themselves. -/
theorem toBytes'_fromBytes' {l : List UInt8} (h : l.getLast? ≠ some 0) :
    toBytes' (fromBytes' l) = l := by
  have hpad := toBytes'_fromBytes'_pad l
  generalize hk : l.length - (toBytes' (fromBytes' l)).length = k at hpad
  cases k with
  | zero => simpa using hpad
  | succ k =>
    exfalso; apply h
    rw [← hpad, List.getLast?_append, List.getLast?_replicate]
    simp

theorem fromBytes'_lt (l : List UInt8) : fromBytes' l < 2 ^ (8 * l.length) := fromBytes'_le

@[simp] theorem toList_BE (n : ℕ) : (BE n).data.toList = toBytesBigEndian n := by
  simp [BE]

theorem fromByteArrayBigEndian_eq (b : ByteArray) :
    fromByteArrayBigEndian b = fromBytes' b.data.toList.reverse := by
  simp [fromByteArrayBigEndian, fromBytesBigEndian, ByteArray.toList_eq_data_toList]

theorem fromByteArrayBigEndian_lt_pow (b : ByteArray) :
    fromByteArrayBigEndian b < 2 ^ (8 * b.size) := by
  rw [fromByteArrayBigEndian_eq]
  simpa using fromBytes'_lt b.data.toList.reverse

/-- Canonical big-endian bytes, without leading zeros, decode and encode back to themselves. -/
theorem BE_fromByteArrayBigEndian {b : ByteArray} (h : b[0]? ≠ some 0) :
    BE (fromByteArrayBigEndian b) = b := by
  apply ByteArray.eq_of_toList_eq
  rw [toList_BE, fromByteArrayBigEndian_eq, toBytesBigEndian, Function.comp_apply,
    toBytes'_fromBytes', List.reverse_reverse]
  rw [List.getLast?_reverse]
  intro h'
  apply h
  rw [ByteArray.getElem?_eq_toList, ← List.head?_eq_getElem?]
  exact h'

/-- Big-endian bytes of size `k` decode and encode back to themselves, padded to `k` bytes. -/
theorem pad_BE_fromByteArrayBigEndian {b : ByteArray} {k : ℕ} (h : b.size = k) :
    ByteArray.zeroes (k - (BE (fromByteArrayBigEndian b)).size) ++ BE (fromByteArrayBigEndian b) = b := by
  subst h
  apply ByteArray.eq_of_toList_eq
  have hpad := toBytes'_fromBytes'_pad b.data.toList.reverse
  have hlen : (BE (fromByteArrayBigEndian b)).size
      = (toBytes' (fromBytes' b.data.toList.reverse)).length := by
    rw [← ByteArray.length_toList, toList_BE, fromByteArrayBigEndian_eq]
    simp [toBytesBigEndian]
  rw [ByteArray.toList_data_append, ByteArray.toList_zeroes, hlen, toList_BE,
    fromByteArrayBigEndian_eq]
  conv => rhs; rw [← List.reverse_reverse b.data.toList, ← hpad]
  simp [toBytesBigEndian]

end Ethereum

open Ethereum

/-! ## Decoding -/

/--
The long-form length of `lenOfLen` bytes after the first byte of `rlp`: it has
no leading zeros, and is at least 56, below which the short form is used.
-/
def longLengthRLP (rlp : ByteArray) (lenOfLen : ℕ) : Option ℕ :=
  if rlp.size < 1 + lenOfLen ∨ rlp[1]? = some 0 then none
  else
    let len := fromByteArrayBigEndian (rlp.extract 1 (1 + lenOfLen))
    if len < 56 then none else some len

/--
The prefix of the canonical RLP item at the start of `rlp`: whether it is a
list, and the offset and length of its payload, which lies within `rlp`.
`rlp` may continue after the item.
-/
def prefixRLP (rlp : ByteArray) : Option (Bool × ℕ × ℕ) :=
  match rlp[0]? with
  | none => none
  | some b₀ =>
    let b := b₀.toNat
    let p : Option (Bool × ℕ × ℕ) :=
      if b < 0x80 then some (false, 0, 1)
      else if b ≤ 0xb7 then
        -- A single byte below `0x80` encodes itself.
        if b - 0x80 = 1 ∧ (rlp[1]?.map UInt8.toNat).getD 0x80 < 0x80 then none
        else some (false, 1, b - 0x80)
      else if b ≤ 0xbf then (longLengthRLP rlp (b - 0xb7)).map ((false, 1 + (b - 0xb7), ·))
      else if b ≤ 0xf7 then some (true, 1, b - 0xc0)
      else (longLengthRLP rlp (b - 0xf7)).map ((true, 1 + (b - 0xf7), ·))
    p.filter λ (_, off, len) ↦ off + len ≤ rlp.size

/-- What `prefixRLP` accepts: a single byte, a short form or a long form. -/
theorem prefixRLP_some {rlp : ByteArray} {isList : Bool} {off len : ℕ}
    (hp : prefixRLP rlp = some (isList, off, len)) :
    off + len ≤ rlp.size ∧ ∃ b₀, rlp[0]? = some b₀ ∧
      ( (isList = false ∧ off = 0 ∧ len = 1 ∧ b₀.toNat < 0x80)
      ∨ (off = 1 ∧ len < 56 ∧ b₀.toNat = (if isList then 0xc0 else 0x80) + len
          ∧ (isList = false → len = 1 → 0x80 ≤ (rlp[1]?.map UInt8.toNat).getD 0x80))
      ∨ (∃ k, off = 1 + k ∧ 1 ≤ k ∧ k ≤ 8 ∧ b₀.toNat = (if isList then 0xf7 else 0xb7) + k
          ∧ rlp[1]? ≠ some 0 ∧ len = fromByteArrayBigEndian (rlp.extract 1 (1 + k))
          ∧ 56 ≤ len)) := by
  unfold prefixRLP at hp
  split at hp
  · cases hp
  rename_i b₀ h₀
  rw [Option.filter_eq_some_iff] at hp
  obtain ⟨hp, hsize⟩ := hp
  simp only [decide_eq_true_eq] at hsize
  refine ⟨hsize, b₀, h₀, ?_⟩
  have hb := UInt8.toNat_lt b₀
  have longCase : ∀ (base : ℕ) (isList' : Bool),
      (longLengthRLP rlp (b₀.toNat - base)).map ((isList', 1 + (b₀.toNat - base), ·))
        = some (isList, off, len) →
      base < b₀.toNat → b₀.toNat ≤ base + 8 →
      isList' = isList ∧ ∃ k, off = 1 + k ∧ 1 ≤ k ∧ k ≤ 8 ∧ b₀.toNat = base + k
        ∧ rlp[1]? ≠ some 0 ∧ len = fromByteArrayBigEndian (rlp.extract 1 (1 + k)) ∧ 56 ≤ len := by
    intro base isList' hp hlo hhi
    rw [Option.map_eq_some_iff] at hp
    obtain ⟨l, hl, hp⟩ := hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    unfold longLengthRLP at hl
    by_cases h₆ : rlp.size < 1 + (b₀.toNat - base) ∨ rlp[1]? = some 0
    · simp [h₆] at hl
    by_cases h₇ : fromByteArrayBigEndian (rlp.extract 1 (1 + (b₀.toNat - base))) < 56
    · simp [h₆, h₇] at hl
    simp only [h₆, h₇, if_false, Option.some.injEq] at hl
    exact ⟨rfl, b₀.toNat - base, rfl, by omega, by omega, by omega, λ h ↦ h₆ (.inr h), hl.symm,
      by omega⟩
  by_cases h₁ : b₀.toNat < 0x80
  · simp only [h₁, if_true, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    exact .inl ⟨rfl, rfl, rfl, h₁⟩
  by_cases h₂ : b₀.toNat ≤ 0xb7
  · simp only [h₁, h₂, if_true, if_false] at hp
    by_cases h₃ : b₀.toNat - 0x80 = 1 ∧ (rlp[1]?.map UInt8.toNat).getD 0x80 < 0x80
    · simp only [h₃, and_self, if_true] at hp; cases hp
    · simp only [h₃, if_false, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      refine .inr (.inl ⟨rfl, by omega, by rw [if_neg (by decide)]; omega, λ _ h ↦ ?_⟩)
      have := not_and.mp h₃ h
      omega
  by_cases h₄ : b₀.toNat ≤ 0xbf
  · simp only [h₁, h₂, h₄, if_true, if_false] at hp
    obtain ⟨rfl, k, hk⟩ := longCase 0xb7 false hp (by omega) (by omega)
    exact .inr (.inr ⟨k, by rw [if_neg (by decide)]; exact hk⟩)
  by_cases h₅ : b₀.toNat ≤ 0xf7
  · simp only [h₁, h₂, h₄, h₅, if_true, if_false, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    exact .inr (.inl ⟨rfl, by omega, by rw [if_pos rfl]; omega, λ h ↦ by cases h⟩)
  · simp only [h₁, h₂, h₄, h₅, if_false] at hp
    obtain ⟨rfl, k, hk⟩ := longCase 0xf7 true hp (by omega) (by omega)
    exact .inr (.inr ⟨k, by rw [if_pos rfl]; exact hk⟩)

theorem prefixRLP_bounds {rlp : ByteArray} {isList : Bool} {off len : ℕ}
    (hp : prefixRLP rlp = some (isList, off, len)) :
    off + len ≤ rlp.size ∧ 0 < off + len ∧ (isList = true → 0 < off) := by
  obtain ⟨hsize, _, _, h⟩ := prefixRLP_some hp
  refine ⟨hsize, ?_, ?_⟩ <;> rcases h with h | h | ⟨k, h⟩ <;> try omega
  intro hl; rw [h.1] at hl; cases hl

/--
Decodes the canonical RLP items whose concatenation is `rlp`, such as the
payload of a list.
-/
def decodeItems (rlp : ByteArray) : Option (List 𝕋) :=
  if rlp.size = 0 then some []
  else
    match _ : prefixRLP rlp with
    | none => none
    | some (isList, off, len) =>
      let payload := rlp.extract off (off + len)
      let item : Option 𝕋 :=
        if _ : isList then 𝕋.𝕃 <$> decodeItems payload else some (.𝔹 payload)
      match item, decodeItems (rlp.extract (off + len) rlp.size) with
      | some t, some ts => some (t :: ts)
      | _, _ => none
termination_by rlp.size
decreasing_by
  all_goals
    obtain ⟨_, _, h₃⟩ := prefixRLP_bounds ‹prefixRLP rlp = some _›
    simp only [ByteArray.size_extract]
    first
    | (have := h₃ ‹_›; omega)
    | omega

/-- Decodes the canonical RLP encoding `rlp` of one item. -/
def deserializeRLP (rlp : ByteArray) : Option 𝕋 :=
  match decodeItems rlp with
  | some [t] => some t
  | _ => none

/-! ## Round trip -/

namespace RLPDecode

theorem toList_cons {rlp : ByteArray} {b₀ : UInt8} (h₀ : rlp[0]? = some b₀) :
    rlp.data.toList = b₀ :: rlp.data.toList.tail := by
  rw [ByteArray.getElem?_eq_toList] at h₀
  cases hl : rlp.data.toList with
  | nil => simp [hl] at h₀
  | cons a l => simp [hl] at h₀; simp [h₀]

/-- The first byte of `rlp` followed by the rest, up to `j`, is `rlp` up to `j`. -/
theorem head_append {rlp : ByteArray} {b₀ : UInt8} {j : ℕ} (h₀ : rlp[0]? = some b₀) (hj : 1 ≤ j) :
    [b₀].toByteArray ++ rlp.extract 1 j = rlp.extract 0 j := by
  apply ByteArray.eq_of_toList_eq
  rw [ByteArray.toList_data_append, List.toList_data_toByteArray, ByteArray.toList_extract,
    ByteArray.toList_extract, toList_cons h₀]
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [List.drop_succ_cons, List.drop_zero, Nat.add_sub_cancel, Nat.sub_zero,
    List.take_succ_cons, List.singleton_append]

theorem extract_append_extract' {rlp : ByteArray} {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    rlp.extract i j ++ rlp.extract j k = rlp.extract i k := by
  rw [ByteArray.extract_append_extract, Nat.min_eq_left hij, Nat.max_eq_right hjk]

/-- The prefix byte `base + n`. -/
theorem prefixByte {b₀ : UInt8} {base : BitVec 8} {n : ℕ} (h : b₀.toNat = base.toNat + n) :
    ([⟨base + n⟩] : List UInt8).toByteArray = [b₀].toByteArray := by
  have hb := UInt8.toNat_lt b₀
  congr 2
  apply UInt8.toNat_inj.mp
  rw [h]
  simp only [UInt8.toNat, BitVec.toNat_add, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat]
  omega

/-- A long-form length: the big-endian bytes after the first byte. -/
theorem longLength {rlp : ByteArray} {k len : ℕ} (hk : 1 ≤ k) (hk8 : k ≤ 8)
    (hsize : 1 + k ≤ rlp.size) (h₁ : rlp[1]? ≠ some 0)
    (hlen : len = fromByteArrayBigEndian (rlp.extract 1 (1 + k))) :
    len < 2 ^ 64 ∧ BE len = rlp.extract 1 (1 + k) ∧ (BE len).size = k := by
  have hsz : (rlp.extract 1 (1 + k)).size = k := by
    simp only [ByteArray.size_extract]; omega
  have hcanon : (rlp.extract 1 (1 + k))[0]? ≠ some 0 := by
    rw [ByteArray.getElem?_eq_toList, ByteArray.toList_extract]
    rw [ByteArray.getElem?_eq_toList] at h₁
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simpa [List.getElem?_take, List.getElem?_drop] using h₁
  have hbe : BE len = rlp.extract 1 (1 + k) := hlen ▸ BE_fromByteArrayBigEndian hcanon
  refine ⟨?_, hbe, hbe ▸ hsz⟩
  have := fromByteArrayBigEndian_lt_pow (rlp.extract 1 (1 + k))
  rw [hsz, ← hlen] at this
  calc len < 2 ^ (8 * k) := this
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)

theorem R_b_prefix {rlp : ByteArray} {off len : ℕ} (hp : prefixRLP rlp = some (false, off, len)) :
    R_b (rlp.extract off (off + len)) = some (rlp.extract 0 (off + len)) := by
  obtain ⟨hsize, b₀, h₀, h | h | ⟨k, h⟩⟩ := prefixRLP_some hp
  · obtain ⟨-, rfl, rfl, hlt⟩ := h
    unfold R_b
    rw [if_pos]
    have hpos : 0 < rlp.size := by omega
    refine ⟨by simp only [ByteArray.size_extract]; omega, ?_⟩
    have hx : (rlp.extract 0 (0 + 1)).data.toList = [b₀] := by
      rw [ByteArray.toList_extract, toList_cons h₀]; simp
    rw [ByteArray.get!_of_toList_eq_cons hx]
    simpa [UInt8.lt_iff_toNat_lt] using hlt
  · obtain ⟨rfl, hlen, hb, hsingle⟩ := h
    have hx : (rlp.extract 1 (1 + len)).size = len := by
      simp only [ByteArray.size_extract]; omega
    unfold R_b
    rw [if_neg, if_pos (by omega), hx, prefixByte (by simpa using hb),
      head_append h₀ (by omega)]
    rintro ⟨h1, h2⟩
    rw [hx] at h1
    subst h1
    have := hsingle rfl rfl
    have hl : 1 < rlp.data.toList.length := by simp; omega
    have hx1 : (rlp.extract 1 (1 + 1)).data.toList = [rlp.data.toList[1]] := by
      rw [ByteArray.toList_extract]
      rw [List.drop_eq_getElem_cons hl]
      simp
    rw [ByteArray.get!_of_toList_eq_cons hx1] at h2
    rw [ByteArray.getElem?_eq_toList, List.getElem?_eq_getElem hl] at this
    simp only [Option.map_some, Option.getD_some] at this
    simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] at h2
    omega
  · obtain ⟨rfl, hk1, hk8, hb, h₁, hlen, h56⟩ := h
    obtain ⟨h64, hbe, hbesz⟩ := longLength hk1 hk8 (by omega) h₁ hlen
    have hx : (rlp.extract (1 + k) (1 + k + len)).size = len := by
      simp only [ByteArray.size_extract]; omega
    unfold R_b
    rw [if_neg (by rw [hx]; omega), if_neg (by rw [hx]; omega), if_pos (by rw [hx]; exact h64)]
    dsimp only
    rw [hx, hbesz, hbe, prefixByte (by simpa using hb), head_append h₀ (by omega),
      extract_append_extract' (by omega) (by omega)]

theorem R_l_prefix {rlp : ByteArray} {off len : ℕ} {l : List 𝕋}
    (hp : prefixRLP rlp = some (true, off, len)) (hs : R_s l = some (rlp.extract off (off + len))) :
    R_l l = some (rlp.extract 0 (off + len)) := by
  obtain ⟨hsize, b₀, h₀, h | h | ⟨k, h⟩⟩ := prefixRLP_some hp
  · cases h.1
  · obtain ⟨rfl, hlen, hb, -⟩ := h
    have hx : (rlp.extract 1 (1 + len)).size = len := by
      simp only [ByteArray.size_extract]; omega
    unfold R_l
    rw [hs]
    simp only
    rw [if_pos (by omega), hx, prefixByte (by simpa using hb), head_append h₀ (by omega)]
  · obtain ⟨rfl, hk1, hk8, hb, h₁, hlen, h56⟩ := h
    obtain ⟨h64, hbe, hbesz⟩ := longLength hk1 hk8 (by omega) h₁ hlen
    have hx : (rlp.extract (1 + k) (1 + k + len)).size = len := by
      simp only [ByteArray.size_extract]; omega
    unfold R_l
    rw [hs]
    simp only
    rw [if_neg (by rw [hx]; omega), if_pos (by rw [hx]; exact h64)]
    rw [hx, hbesz, hbe,
      prefixByte (by simpa using hb), head_append h₀ (by omega),
      extract_append_extract' (by omega) (by omega)]

end RLPDecode

open RLPDecode in
/-- The items that `decodeItems` decodes encode back to its input. -/
theorem decodeItems_roundtrip (rlp : ByteArray) (ts : List 𝕋) (h : decodeItems rlp = some ts) :
    R_s ts = some rlp := by
  rw [decodeItems] at h
  split at h
  · rename_i h0
    cases h
    simp only [R_s, Option.some.injEq]
    apply ByteArray.eq_of_toList_eq
    simp [List.eq_nil_of_length_eq_zero (by simpa using h0 : rlp.data.toList.length = 0)]
  · split at h
    · cases h
    · rename_i isList off len hp
      have hbounds := prefixRLP_bounds hp
      have hsplit : rlp.extract 0 (off + len) ++ rlp.extract (off + len) rlp.size = rlp := by
        rw [extract_append_extract' (by omega) hbounds.1, ByteArray.extract_zero_size]
      cases hrest : decodeItems (rlp.extract (off + len) rlp.size) with
      | none =>
        simp only [hrest] at h
        split at h <;> simp_all
      | some ts' =>
        have ihRest := decodeItems_roundtrip _ ts' hrest
        cases isList with
        | true =>
          cases hitems : decodeItems (rlp.extract off (off + len)) with
          | none => simp [hitems, hrest] at h
          | some items =>
            simp only [hitems, hrest, dite_true, Option.map_eq_map, Option.map_some,
              Option.some.injEq] at h
            subst h
            have hrlp : RLP (.𝕃 items) = some (rlp.extract 0 (off + len)) := by
              unfold RLP; exact R_l_prefix hp (decodeItems_roundtrip _ _ hitems)
            simp only [R_s, hrlp, ihRest, hsplit]
        | false =>
          simp only [hrest, Bool.false_eq_true, dite_false, Option.some.injEq] at h
          subst h
          have hrlp : RLP (.𝔹 (rlp.extract off (off + len))) = some (rlp.extract 0 (off + len)) := by
            unfold RLP; exact R_b_prefix hp
          simp only [R_s, hrlp, ihRest, hsplit]
termination_by rlp.size
decreasing_by
  all_goals
    obtain ⟨_, _, h₃⟩ := prefixRLP_bounds ‹prefixRLP rlp = some _›
    simp only [ByteArray.size_extract]
    first
    | (have := h₃ rfl; omega)
    | omega

/-- A tree that `deserializeRLP` decodes encodes back to its input. -/
theorem deserializeRLP_roundtrip {rlp : ByteArray} {t : 𝕋} (h : deserializeRLP rlp = some t) :
    RLP t = some rlp := by
  unfold deserializeRLP at h
  split at h
  · rename_i ht
    cases h
    have := decodeItems_roundtrip _ _ ht
    unfold R_s at this
    cases hr : RLP t <;> simp [hr, R_s] at this
    simp [← this]
  · cases h

/-- Every item of a list that has an encoding has one. -/
theorem R_s_isSome_of_mem {l : List 𝕋} {t : 𝕋} (h : (R_s l).isSome) (ht : t ∈ l) :
    (RLP t).isSome := by
  induction l with
  | nil => cases ht
  | cons u us ih =>
    unfold R_s at h
    cases hu : RLP u <;> cases hus : R_s us <;> simp [hu, hus] at h
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [hu]
    · exact ih (by simp [hus]) ht

theorem RLP_isSome_of_mem {l : List 𝕋} {t : 𝕋} (h : (RLP (.𝕃 l)).isSome) (ht : t ∈ l) :
    (RLP t).isSome := by
  apply R_s_isSome_of_mem _ ht
  simp only [RLP, R_l] at h
  cases hs : R_s l <;> simp [hs] at h ⊢
