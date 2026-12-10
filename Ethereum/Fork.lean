/-!
# Execution-layer forks

The semantics is parametric in the active execution-layer fork. A block's
fork follows from its timestamp, and is the same for everything the block
executes, so it is not part of the state or of the execution environment: the
block, transaction (`Υ`), message-call (`Θ`), contract-creation
(`Lambda`) and execution (`Ξ`, `X`, `step`) functions take it as an
argument, and pass it on unchanged.

Fork-dependent rules do not compare forks. Each one tests the flag of the EIP
that introduced it in `Fork.spec`, the `ForkSpec` of the fork, for example
`fork.spec.eip7702`. The table `Fork.spec` is the single place that says which
EIPs a fork enables. `Fork.spec_monotone` checks that a later fork never
disables an EIP enabled by an earlier one.

Only the forks from Cancun onward are modelled.
-/

namespace Ethereum

/-- Execution-layer forks supported by the model, in activation order. -/
inductive Fork where
  | cancun
  | prague
  | osaka
  /-- Blob-parameter-only forks (EIP-7892). They differ from Osaka only in
      their blob schedule. -/
  | bpo1
  | bpo2
  | bpo3
  | bpo4
deriving BEq, DecidableEq, Inhabited, Repr

namespace Fork

/-- Position of the fork in activation order. -/
def rank : Fork → Nat
  | .cancun => 0
  | .prague => 1
  | .osaka => 2
  | .bpo1 => 3
  | .bpo2 => 4
  | .bpo3 => 5
  | .bpo4 => 6

instance : LE Fork := ⟨fun a b => a.rank ≤ b.rank⟩
instance : LT Fork := ⟨fun a b => a.rank < b.rank⟩

instance (a b : Fork) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))
instance (a b : Fork) : Decidable (a < b) := inferInstanceAs (Decidable (a.rank < b.rank))

theorem le_def {a b : Fork} : a ≤ b ↔ a.rank ≤ b.rank := Iff.rfl

@[simp] theorem cancun_le (f : Fork) : Fork.cancun ≤ f := Nat.zero_le _

def all : List Fork := [.cancun, .prague, .osaka, .bpo1, .bpo2, .bpo3, .bpo4]

/-- The fork names used by the `ethereum/execution-spec-tests` fixtures. -/
def name : Fork → String
  | .cancun => "Cancun"
  | .prague => "Prague"
  | .osaka => "Osaka"
  | .bpo1 => "BPO1"
  | .bpo2 => "BPO2"
  | .bpo3 => "BPO3"
  | .bpo4 => "BPO4"

end Fork

/-- The activation of `fork` at the first block whose timestamp is at least `timestamp`. -/
structure ForkActivation where
  fork      : Fork
  timestamp : Nat
deriving BEq, DecidableEq, Repr

/--
The activations of a chain's forks, in order: each one is of a later fork
than `genesis` and the activations before it, at a timestamp no earlier than
theirs.
-/
def ForkActivation.Ordered (genesis : Fork) (activations : List ForkActivation) : Prop :=
  (∀ a ∈ activations, genesis < a.fork)
    ∧ activations.Pairwise λ a b ↦ a.fork < b.fork ∧ a.timestamp ≤ b.timestamp

instance (genesis : Fork) (activations : List ForkActivation) :
    Decidable (ForkActivation.Ordered genesis activations) :=
  inferInstanceAs (Decidable (_ ∧ _))

/--
The fork history of a chain: the fork at genesis, and the forks that
activate after it, in order.
-/
structure ForkSchedule where
  genesis     : Fork
  activations : List ForkActivation
  ordered     : ForkActivation.Ordered genesis activations

instance : Inhabited ForkSchedule := ⟨⟨.cancun, [], by simp [ForkActivation.Ordered]⟩⟩

instance : Repr ForkSchedule where
  reprPrec s _ := s!"ForkSchedule {repr s.genesis} {repr s.activations}"

namespace ForkSchedule

/-- The chain that has `fork` from genesis on. -/
def single (fork : Fork) : ForkSchedule := ⟨fork, [], by simp [ForkActivation.Ordered]⟩

/-- The schedule with these activations, if they are in order. -/
def ofActivations? (genesis : Fork) (activations : List ForkActivation) : Option ForkSchedule :=
  if h : ForkActivation.Ordered genesis activations then some ⟨genesis, activations, h⟩ else none

/-- The fork of the blocks with timestamp `timestamp`: the last one activated by then. -/
def activeFork (s : ForkSchedule) (timestamp : Nat) : Fork :=
  s.activations.foldl (λ fork a ↦ if a.timestamp ≤ timestamp then a.fork else fork) s.genesis

private theorem foldl_le {t₁ t₂ : Nat} (ht : t₁ ≤ t₂) :
    ∀ (l : List ForkActivation) (f₁ f₂ : Fork),
      l.Pairwise (λ a b ↦ a.fork < b.fork ∧ a.timestamp ≤ b.timestamp) →
      (∀ a ∈ l, f₁ < a.fork) → f₁ ≤ f₂ →
      l.foldl (λ fork a ↦ if a.timestamp ≤ t₁ then a.fork else fork) f₁
        ≤ l.foldl (λ fork a ↦ if a.timestamp ≤ t₂ then a.fork else fork) f₂
  | [], _, _, _, _, h => h
  | a :: l, f₁, f₂, hl, hf₁, h => by
    rw [List.pairwise_cons] at hl
    have ha := hf₁ a List.mem_cons_self
    simp only [List.foldl_cons]
    apply foldl_le ht l _ _ hl.2
    · split
      · exact λ b hb ↦ (hl.1 b hb).1
      · exact λ b hb ↦ hf₁ b (List.mem_cons_of_mem _ hb)
    · simp only [Fork.le_def] at h ⊢
      have ha' : f₁.rank < a.fork.rank := ha
      split <;> split <;> omega

/-- A later block never has an earlier fork. -/
theorem activeFork_mono (s : ForkSchedule) {t₁ t₂ : Nat} (ht : t₁ ≤ t₂) :
    s.activeFork t₁ ≤ s.activeFork t₂ :=
  foldl_le ht s.activations s.genesis s.genesis s.ordered.2 s.ordered.1 (Fork.le_def.mpr (Nat.le_refl _))

end ForkSchedule

def GAS_PER_BLOB : Nat := 2 ^ 17

/-- Blob parameters of a fork (EIP-7840). -/
structure BlobSchedule where
  targetBlobs : Nat
  maxBlobs : Nat
  baseFeeUpdateFraction : Nat
deriving BEq, DecidableEq, Inhabited, Repr

namespace BlobSchedule

def targetBlobGas (schedule : BlobSchedule) : Nat := schedule.targetBlobs * GAS_PER_BLOB
def maxBlobGas (schedule : BlobSchedule) : Nat := schedule.maxBlobs * GAS_PER_BLOB

end BlobSchedule

/--
The rules of a fork: one flag for each EIP after Cancun that changes the
execution layer, and the blob schedule. Every flag defaults to `false`, so the
Cancun rules are the record with no flag set.
-/
structure ForkSpec where
  -- Prague
  /-- EIP-2537: the BLS12-381 precompiles at `0x0b` to `0x11`. -/
  eip2537 : Bool := false
  /-- EIP-2935: the parent block hash is stored by a system call. -/
  eip2935 : Bool := false
  /-- EIP-7623: the calldata floor on the gas a transaction is charged. -/
  eip7623 : Bool := false
  /-- EIP-7685: execution-layer requests in the block header. The requests
      are the EIP-6110 deposits, the EIP-7002 withdrawals and the EIP-7251
      consolidations. -/
  eip7685 : Bool := false
  /-- EIP-7702: set-code transactions and delegation designators. -/
  eip7702 : Bool := false
  -- Osaka
  /-- EIP-7594: at most 6 blobs per transaction. -/
  eip7594 : Bool := false
  /-- EIP-7823: `EXPMOD` input lengths are bounded by 1024 bytes. -/
  eip7823 : Bool := false
  /-- EIP-7825: the transaction gas limit is capped at `2 ^ 24`. -/
  eip7825 : Bool := false
  /-- EIP-7883: the `EXPMOD` repricing. -/
  eip7883 : Bool := false
  /-- EIP-7918: the blob base fee is bounded below by execution costs. -/
  eip7918 : Bool := false
  /-- EIP-7934: the RLP-encoded block size limit. -/
  eip7934 : Bool := false
  /-- EIP-7939: the `CLZ` instruction. -/
  eip7939 : Bool := false
  /-- EIP-7951: the secp256r1 verifier precompile at `0x100`. -/
  eip7951 : Bool := false
  /-- The blob schedule. Its changes (EIP-7691 in Prague, the BPO forks of
      EIP-7892) need no flag. -/
  blobSchedule : BlobSchedule
deriving BEq, DecidableEq, Repr

namespace ForkSpec

/-- The EIP flags of a spec. Keep in sync with the fields of `ForkSpec`. -/
def flags (s : ForkSpec) : List Bool :=
  [ s.eip2537, s.eip2935, s.eip7623, s.eip7685, s.eip7702
  , s.eip7594, s.eip7823, s.eip7825, s.eip7883, s.eip7918, s.eip7934, s.eip7939, s.eip7951 ]

/-- Every EIP enabled in `a` is enabled in `b`. -/
def Extends (b a : ForkSpec) : Prop :=
  (a.flags.zip b.flags).all (fun (x, y) => !x || y) = true

instance (b a : ForkSpec) : Decidable (b.Extends a) := inferInstanceAs (Decidable (_ = _))

def cancun : ForkSpec where
  blobSchedule := ⟨3, 6, 3338477⟩

def prague : ForkSpec :=
  { cancun with
    eip2537 := true
    eip2935 := true
    eip7623 := true
    eip7685 := true
    eip7702 := true
    -- EIP-7691
    blobSchedule := ⟨6, 9, 5007716⟩ }

def osaka : ForkSpec :=
  { prague with
    eip7594 := true
    eip7823 := true
    eip7825 := true
    eip7883 := true
    eip7918 := true
    eip7934 := true
    eip7939 := true
    eip7951 := true }

end ForkSpec

namespace Fork

/-- The rules of each fork. The BPO forks (EIP-7892) are Osaka with another
    blob schedule. BPO1 and BPO2 are the mainnet values. BPO3 and BPO4 are
    test-only forks, with the values used by the `execution-spec-tests`
    fixtures. -/
def spec : Fork → ForkSpec
  | .cancun => .cancun
  | .prague => .prague
  | .osaka => .osaka
  | .bpo1 => { ForkSpec.osaka with blobSchedule := ⟨10, 15, 8346193⟩ }
  | .bpo2 => { ForkSpec.osaka with blobSchedule := ⟨14, 21, 11684671⟩ }
  | .bpo3 => { ForkSpec.osaka with blobSchedule := ⟨21, 32, 20609697⟩ }
  | .bpo4 => { ForkSpec.osaka with blobSchedule := ⟨14, 21, 13739630⟩ }

/-- A later fork enables every EIP of an earlier one. -/
theorem spec_monotone {a b : Fork} (h : a ≤ b) : b.spec.Extends a.spec := by
  revert h
  cases a <;> cases b <;> decide

/-- The EIP-7883 `EXPMOD` pricing only applies together with the EIP-7823
    input bounds. -/
theorem eip7823_of_eip7883 {fork : Fork} (h : fork.spec.eip7883 = true) :
    fork.spec.eip7823 = true := by
  revert h
  cases fork <;> decide

end Fork

/-- Chain configuration: the fork history and the chain id. -/
structure ChainConfig where
  forks   : ForkSchedule
  chainId : Nat := 1
deriving Inhabited, Repr

namespace ChainConfig

def activeFork (config : ChainConfig) (timestamp : Nat) : Fork :=
  config.forks.activeFork timestamp

end ChainConfig

end Ethereum
