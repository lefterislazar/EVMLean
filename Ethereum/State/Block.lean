import Mathlib.Data.Finset.Basic

import Ethereum.RLPDecode
import Ethereum.State.BlockHeader
import Ethereum.State.Transaction
import Ethereum.State.Withdrawal

namespace Ethereum

instance : Repr (Finset BlockHeader) := ⟨λ _ _ ↦ "Dummy Repr for ommers. TODO - change this :)."⟩

/-- The RLP encoding of the block with these contents. -/
def encodeBlock
  (header : BlockHeader)
  (transactions : Array Transaction)
  (ommers : Array BlockHeader)
  (withdrawals : Array Withdrawal)
  : Option ByteArray
:= do
  let transactions ← transactions.toList.mapM Transaction.to𝕋
  RLP <| .𝕃
    [ header.to𝕋
    , .𝕃 transactions
    , .𝕃 (ommers.toList.map BlockHeader.to𝕋)
    , .𝕃 (withdrawals.toList.map Withdrawal.to𝕋)
    ]

/--
A block. Its hash, its encoding and its trie roots follow from its contents
(`Block.hash`, `Block.encode`, …), except for the size of its encoding, which
EIP-7934 bounds: the block keeps it, with the proof that it is the size of
its encoding, so that it need not be encoded again.
-/
structure Block where
  header       : BlockHeader
  transactions : Array Transaction
  ommers       : Array BlockHeader
  withdrawals  : Array Withdrawal
  size         : ℕ
  size_eq      : (encodeBlock header transactions ommers withdrawals).map ByteArray.size = some size

namespace Block

def encode (b : Block) : Option ByteArray :=
  encodeBlock b.header b.transactions b.ommers b.withdrawals

/-- The header of a block has an encoding, since the block has one. -/
theorem header_encodable (b : Block) : (RLP b.header.to𝕋).isSome := by
  have h := b.size_eq
  unfold encodeBlock at h
  cases ht : b.transactions.toList.mapM Transaction.to𝕋 with
  | none => simp [ht] at h
  | some ts =>
    simp only [ht, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨_, hx, _⟩ := h
    exact RLP_isSome_of_mem (by rw [hx]; rfl) List.mem_cons_self

/-- The hash of the block, that of its header. -/
def hash (b : Block) : UInt256 := b.header.hash b.header_encodable

/-- The root of the trie of the block's transactions, which its header commits to. -/
def transactionsRoot (b : Block) : Option ByteArray := do
  Transaction.computeTrieRoot (← b.transactions.mapM Transaction.encode)

/-- The root of the trie of the block's withdrawals (EIP-4895), which its header commits to. -/
def withdrawalsRoot (b : Block) : Option ByteArray := do
  Withdrawal.computeTrieRoot (← b.withdrawals.mapM (RLP ∘ Withdrawal.to𝕋))

end Block

/--
A block of the chain, with the state after it and the hashes of the most
recent blocks up to it (at most 256, oldest first and the block itself last),
which are the `BLOCKHASH` history of its children.
-/
structure ProcessedBlock where
  hash         : UInt256
  blockHeader  : BlockHeader
  σ            : AccountMap
  recentHashes : Array UInt256
deriving Inhabited

/--
The blocks known to the chain, from its genesis block, in the order they were added.
-/
structure BlockChain where
  blocks : Array ProcessedBlock
deriving Inhabited

namespace BlockChain

/-- The chain of the genesis block `hash`, with header `header` and state `σ`. -/
def genesis (hash : UInt256) (header : BlockHeader) (σ : AccountMap) : BlockChain :=
  ⟨#[⟨hash, header, σ, #[hash]⟩]⟩

/-- The block `hash` of the chain, if it has one. -/
def find? (chain : BlockChain) (hash : UInt256) : Option ProcessedBlock :=
  -- Usually the block sought is the last one added.
  chain.blocks.findRev? (·.hash = hash)

/-- The last block added to the chain. -/
def head? (chain : BlockChain) : Option ProcessedBlock :=
  chain.blocks.back?

/-- Adds the block `hash`, a child of `parent`, with header `header` and state `σ`. -/
def push
  (chain : BlockChain)
  (parent : ProcessedBlock)
  (hash : UInt256)
  (header : BlockHeader)
  (σ : AccountMap)
  : BlockChain
:=
  let hashes := parent.recentHashes.push hash
  let recentHashes := hashes.extract (hashes.size - 256) hashes.size
  ⟨chain.blocks.push ⟨hash, header, σ, recentHashes⟩⟩

end BlockChain

/--
What the execution of a block depends on, other than the state and the fork:
its header and the hashes of its most recent ancestors (at most 256, oldest
first and the parent last), for `BLOCKHASH`.
-/
structure BlockEnv where
  header      : BlockHeader
  blockHashes : Array UInt256

/--
What the execution of a block's body accumulates, for its validation against
the header: the gas and blob gas of its transactions, their receipts and logs,
and, from Prague, its EIP-7685 requests, by type.
-/
structure BlockOutput where
  gasUsed     : ℕ := 0
  blobGasUsed : ℕ := 0
  receipts    : Array TransactionReceipt := #[]
  logs        : LogSeries := #[]
  requests    : List (UInt8 × ByteArray) := []
deriving Inhabited

end Ethereum
