import Ethereum.State.BlockDecode

/-!
# Tests of the RLP decoder

The decoder accepts only canonical encodings, so that each encoding decodes to
exactly one tree (`deserializeRLP_roundtrip` proves the other direction). The
conformance fixtures hardly exercise non-canonical input, so these checks run
when this file is compiled: a failing `#guard` fails the build.
-/

namespace CryptoTests.RLP

open Ethereum

private def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩
private def ones (n : ℕ) : ByteArray := bytes (List.replicate n 1)

private def decodes (l : List UInt8) : Bool := (deserializeRLP (bytes l)).isSome

-- Canonical encodings
#guard deserializeRLP (bytes [0x05]) == some (.𝔹 (bytes [0x05]))
#guard deserializeRLP (bytes [0x80]) == some (.𝔹 .empty)
#guard deserializeRLP (bytes [0x81, 0x80]) == some (.𝔹 (bytes [0x80]))
#guard deserializeRLP (bytes [0xc0]) == some (.𝕃 [])
#guard deserializeRLP (bytes [0xc4, 0x01, 0x82, 0x02, 0x03])
  == some (.𝕃 [.𝔹 (bytes [0x01]), .𝔹 (bytes [0x02, 0x03])])
#guard (deserializeRLP (bytes [0xb8, 56] ++ ones 56)).isSome
#guard (deserializeRLP (bytes [0xb9, 0x01, 0x00] ++ ones 256)).isSome

-- Decoding inverts encoding.
#guard
  let t := 𝕋.𝕃 ((List.range 70).map λ i ↦ .𝔹 (ones i))
  (RLP t >>= deserializeRLP) == some t

-- Non-canonical or malformed encodings
#guard !decodes []
#guard !decodes [0xc0, 0xff]                       -- trailing bytes
#guard !decodes [0x81, 0x05]                       -- a byte below `0x80` encodes itself
#guard !decodes [0xb8, 0x01, 0x05]                 -- long form for a short string
#guard !decodes [0xf8, 0x01, 0x05]                 -- long form for a short list
#guard (deserializeRLP (bytes [0xb9, 0x00, 56] ++ ones 56)).isNone  -- length with a leading zero
#guard !decodes [0x83, 0x01]                       -- truncated string
#guard !decodes [0xc2, 0x83, 0x01]                 -- list with a truncated item
#guard !decodes [0xc3, 0x01, 0x02]                 -- list shorter than its prefix says
#guard !decodes [0x05, 0x05]                       -- two items, not one

-- Scalars have no leading zeros and fit their type.
private def malformed : EVM.Exception := .BlockException .RLP_STRUCTURES_ENCODING
#guard (validateScalar (bytes []) 256 malformed).toOption == some 0
#guard (validateScalar (bytes [0x01, 0x00]) (2 ^ 16) malformed).toOption == some 256
#guard (validateScalar (bytes [0x00]) 256 malformed).toOption == none
#guard (validateScalar (bytes [0x00, 0x01]) (2 ^ 16) malformed).toOption == none
#guard (validateScalar (bytes [0x01, 0x00]) 256 malformed).toOption == none

end CryptoTests.RLP
