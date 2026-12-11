# Main Changes from Nethermind's EVMYulLean

This repository is derived from Nethermind's
[EVMYulLean](https://github.com/NethermindEth/EVMYulLean), but has a narrower
focus: supporting proof development over the EVM semantics.

The changes favor definitions that are easier to inspect and reason about in
Lean. Some of them trade executable performance for simpler proof obligations
or a smaller trusted surface. They do not relax the behavioral compatibility
target. The conformance suite has changed: the EVM model is tested against the
execution-spec-tests fixtures for every fork it supports, from Cancun to Osaka,
instead of the EthereumTests Cancun suite used by the original project, which
remains available as a secondary suite.

This document summarizes the main conceptual differences. It is not intended to
be an exhaustive file-by-file changelog.

## Updated Lean Version

The project was ported to a newer version of Lean. The resulting compatibility
changes are not intended to alter the modeled EVM behavior.

## EVM-Only Model

The Yul model and its tests were removed. The generic layer that distinguished
EVM operations and state from their Yul counterparts was also specialized to
the EVM.

As part of this change, the previous split between generic state, shared machine
state, and EVM state was simplified into the EVM-specific structures in
`Ethereum/State.lean` and `Ethereum/MachineState.lean`. This removes Yul-related
parameters and projections from EVM proofs, at the cost of no longer providing
Yul semantics.

## Reduced Use of Fuel

The original model threaded an explicit fuel argument through most of the
execution semantics. Reaching zero fuel produced an `OutOfFuel` exception,
independently of the EVM's own gas and call-depth limits.

In this repository, recursive message calls and contract creation instead use
the EVM call-depth bound to justify termination. The outer opcode loop `X`
retains fuel, but its caller derives that fuel from the available gas rather
than exposing an independent execution parameter.

This makes the high-level semantics less dependent on an artificial termination
mechanism while preserving a structurally recursive opcode loop. The associated
proof in `Ethereum/Theory/NoOutOfFuel.lean` connects fuel exhaustion to gas
consumption.

## Zero-Saturating Gas

Available gas was changed from `UInt256`, whose subtraction wraps modulo
`2^256`, to the zero-saturating `Sat256` type in `Ethereum/Sat256.lean`.
Out-of-gas checks still occur before gas is charged.

The new representation prevents modular underflow from appearing in
intermediate definitions and provides simpler monotonicity and subtraction
lemmas for proofs.

## Transparent `ByteArray.zeroes`

The original `ByteArray.zeroes` was an opaque Lean function implemented through
the C FFI. It is now defined transparently in Lean using `Array.replicate`.

This is slower during execution, but it lets proofs inspect the definition
directly and removes one foreign primitive from the trusted surface. The change
is contained primarily in `Ethereum/Wheels.lean`.

## Pure Lean Ethereum Keccak-256

The Keccak-256 operation used throughout the EVM semantics was moved from an
opaque C FFI declaration to the transparent implementation in
`Ethereum/Crypto/Keccak256.lean`. It implements the 24 rounds of
Keccak-f[1600] over a 25-lane `UInt64` state, the 1088-bit sponge rate,
little-endian lane encoding, and Ethereum's legacy `0x01` padding suffix. Both
single- and multi-block inputs are handled, including the final-rate-byte
`0x81` padding case.

The implementation exposes `Ethereum.Crypto.Keccak256.round`,
`Ethereum.Crypto.Keccak256.permute`, and `Ethereum.Crypto.Keccak256.referenceHash`;
`Ethereum.KEC` is the name used by the executable semantics and replaces the
former `ffi.KEC` name. The state and rate-block dimensions are represented by
fixed-size vectors.

`Ethereum.KEC` is `Ethereum.Crypto.Keccak256.hash`, a second implementation over 25
`Nat` lanes (`Ethereum.Crypto.Keccak256.Lanes`) with the round written out lane by
lane and the padded input read as one number, so that the kernel evaluates
concrete hashes with its GMP-backed `Nat` operations (about 20 ms per function
selector instead of 3 s). `hash_eq_referenceHash` proves `hash` equal to
`referenceHash` on all inputs and, as a `csimp` lemma, makes compiled code run
`referenceHash`. `hash_size_eq_32` proves the output size. This reduces the trusted
surface and makes concrete Keccak computations available to kernel reduction,
at a significant executable-performance cost relative to the C implementation.
It is not yet a mathematical proof that the implementation refines an
independent Keccak specification. We trust that the implementation is valid
by conformance to the EEST.

## Pure Lean Cryptography

The remaining cryptographic primitives, formerly C functions linked through
the FFI (SHA-256 and BLAKE2 `F`) or Python scripts run as helper processes
(signature recovery, RIPEMD-160, alt_bn128, BLS12-381, KZG point evaluation,
secp256r1 and trie roots), are implemented in Lean in `Ethereum/Crypto` and
`Ethereum/State/TrieRoot.lean`. The build no longer compiles C code and the
semantics no longer starts processes; `totallySafePerformIO` is gone.

## Proved Precompile Output Sizes

Each cryptographic primitive comes with a theorem bounding the size of its
successful results: 32 bytes for SHA-256, SNARKV and RIPEMD-160's EVM result,
64 bytes for BN addition, BN multiplication, BLAKE2 F and point evaluation,
and the EIP-2537 size of each BLS12-381 operation. With these,
`Ethereum/Theory/ReturnDataBound.lean` proves its precompile return-size bounds
without axioms or runtime size checks. The theorems constrain output shape
only; the cryptographic correctness of the implementations remains outside
the Lean proof.

## Added `Xstep`

The body of the opcode loop was factored into `Xstep`, representing one opcode
in the current call frame. The recursive loop `X` is then expressed by repeated
applications of this step.

An `Xstep` can still execute a nested message call or contract creation when the
current opcode requires it. The boundary is nevertheless useful for stating
per-opcode properties and reasoning about finite execution sequences.

The definitions are in `Ethereum/Semantics.lean`, with supporting results in
`Ethereum/Theory/ProgressLemmas.lean` and
`Ethereum/Theory/GasLemmas.lean`.

## Simplified Exception Paths

After recursive calls were moved away from explicit fuel, `Lambda` and `Theta`
no longer needed to return exceptions solely to carry fuel exhaustion. They now
return their semantic results directly, while exceptional execution of nested
EVM code is still represented as a failed call or contract creation.

This also follows the presentation in the
[Yellow Paper](https://ethereum.github.io/yellowpaper/paper.pdf), where
`Lambda` and `Theta` return semantic result tuples rather than propagating a
separate exception result.

This does not remove EVM exceptions generally. Opcode-level exceptional halts
and the exception result of the opcode loop remain part of the model.

## Added EVM Proof Library

The [`Ethereum/Theory`](Ethereum/Theory/README.md) directory contains the proof
development built over the EVM model. It includes results about opcode behavior,
gas consumption, execution progress, account locality, storage preservation and
extensionality, and return-data bounds.

## Fork-Parametric Semantics

The original model implemented Cancun only. The semantics is now parametric in
the execution-layer fork (`Ethereum/Fork.lean`), covering Cancun, Prague, Osaka
and the blob-parameter-only forks. A block's fork follows from its timestamp,
so it is not part of the state or of the execution environment: the block,
transaction (`Υ`), message-call (`Θ`), contract-creation (`Lambda`) and
execution (`Ξ`, `X`, `Xstep`, `step`) functions take it as an argument and pass
it on unchanged. Fork-dependent rules test the flag of the EIP that introduced
them in `Fork.spec`, the single table of the EIPs each fork enables. The proofs
in `Ethereum/Theory` quantify over the fork, so they apply to every supported
fork.

A chain configuration holds a `ForkSchedule`: the fork at genesis and the forks
that activate later, each at a block timestamp, with the proof that the
activations are in order. `activeFork_mono` proves that a later block never has
an earlier fork.

The precompile dispatch was factored into `Ξ_PRECOMPILE`, with
`Ξ_PRECOMPILE_induction` lifting a property of every precompile to the
dispatch, and the access-list update of a message call into `callSubstate`.
The `EXPMOD` precompile no longer truncates bases longer than 32 bytes.

## Block and Transaction Environments

The original execution environment carried the block's header, every past
block with its account map, and the transaction's sender, gas price and blob
hashes, which `Θ`, `Lambda` and `Υ` also took as separate arguments. The chain
id was a global constant.

The execution environment now holds a `BlockEnv`, with what executions in a
block depend on (the chain id, the header fields the EVM reads and the hashes
of the ancestor blocks), and a `TransactionEnv`, with what executions in a
transaction depend on (the origin, the effective gas price, the blob versioned
hashes and the state at the start of the transaction). The chain id comes from
the chain configuration, and `BLOCKHASH` reads the ancestors' hashes instead of
indexing the whole chain. These are in `Ethereum/State/ExecutionEnv.lean`.

## Block Layer Separated from the EVM State

The original block layer took the chain history and its own bookkeeping (the
gas used in the block, the receipts) from the EVM `State`. These fields are
removed from `State`. A `BlockChain` holds the processed blocks, each with its
post-state and recent hashes, and a block may extend any of them. The
block-level functions (`executeSystemCall`, `applyTransaction`, `applyBody`,
`validateBlock`) take a `BlockEnv` and a `BlockOutput` and return the account
map.

## Strict RLP Decoding

The original RLP decoder accepted non-canonical encodings, so that a block's
hash, size and trie roots depended on its bytes, and was defined by `partial`
functions. The decoder in `Ethereum/RLPDecode.lean` accepts only canonical
items, terminates by recursion on the size of its input, and comes with
`deserializeRLP_roundtrip`, which proves that a decoded tree encodes back to its
input.

Block decoding (`Ethereum/State/BlockDecode.lean`) checks every field against
its type, and each parser proves that encoding what it parses gives back its
input. A `Block` therefore keeps only its header, transactions, ommers,
withdrawals and encoded size, and its hash and trie roots are computed from it
rather than recorded from the decoded bytes.

## Contract Creation Without EIP-7610

The original model followed EIP-7610: a contract creation failed at an address
with non-empty storage. EIP-7610 has since been removed from every fork by the
execution specs. A creation now fails only at an address with a nonzero nonce
or code, as in EIP-684, and otherwise starts from empty storage. The original
value of a storage slot used by `SSTORE` gas accounting is 0 for an account
created in the transaction. The legacy EthereumTests files filled with EIP-7610
are skipped.
