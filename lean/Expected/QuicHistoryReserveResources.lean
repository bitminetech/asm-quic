import Expected.QuicHistoryReserveContract
import Reference.QuicHeapFree

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc

def retained (a : Input) := mandatorySuffix a.ring a.history.entries
def needed (a : Input) := a.requestSlots + (retained a).length
def requestBytes (a : Input) := 24 * needed a

def blockExtent (start : Nat) (b : Block) : Extent := ⟨start+b.offset,blockBytes b.order⟩

structure Resources (a : Input) where
  heap : Heap a.readByte a.bytes
  low : 16 ≤ heap.top
  high : heap.top ≤ 40
  region : a.heap = ⟨heap.start,blockBytes heap.top⟩
  free : ∀ j, (∃ x ∈ a.freeBlocks, x.1 = j) ↔ ∃ p, p ∈ heap.freeList j
  owned : ∀ x ∈ a.sentBlock :: a.historyBlock.toList,
    ∃ b ∈ heap.blocks, b.free = false ∧ x = blockExtent heap.start b

def selection (r : Resources a) := select a.readByte (blockBytes r.heap.top) (requestBytes a)

def payload (x : Option Extent) : Nat :=
  x.elim 0 (fun b => b.start + 16)

def descriptor (a : Input) (cap : Nat) := a.sentBlock.start + 16 + 128 * cap
def keptStart (a : Input) :=
  payload a.historyBlock + 24 * (a.history.entries.length - (retained a).length)

def recordAt (a : Input) (cap head i : Nat) :=
  a.sentBlock.start + 16 + 128 * ((head + i) % cap)

def endpoint (m : Bytes) (p : Nat) : Endpoint :=
  ⟨readLE m (p+8) 8,(readLE m (p+16) 8).testBit 24,(readLE m (p+16) 8).testBit 25⟩

def entryAt (m : Bytes) (p : Nat) : Entry :=
  ⟨readLE m p 8,readLE m (p+8) 8,readLE m (p+16) 8 % 4,(readLE m (p+16) 8).testBit 2⟩

structure Layout (a : Input) where
  resources : Resources a
  cap : Nat
  head : Nat
  admitted : Admitted a
  connSize : a.connection.bytes = 2520
  connStart : 1480 ≤ a.connection.start
  alignment : a.connection.start % 8 = 0
  table : a.connection.start + a.connection.bytes ≤ a.heap.start
  sent : readLE a.readByte (a.connection.start+2192) 8 = a.sentBlock.start+16
  capacity : readLE a.readByte (a.connection.start+2200) 8 = cap
  ringHead : readLE a.readByte (a.connection.start+2208) 8 = head
  count : readLE a.readByte (a.connection.start+2216) 8 = a.ring.length
  inside : head < cap ∨ (head = 0 ∧ cap = 0)
  occupied : a.ring.length ≤ cap
  trailer : 16 + 128*cap + 24 ≤ a.sentBlock.bytes
  slots : ∀ i (hi : i < a.ring.length), endpoint a.readByte (recordAt a cap head i) = a.ring[i]
  offset : readLE a.readByte (descriptor a cap) 8 = payload a.historyBlock
  room : readLE a.readByte (descriptor a cap + 8) 8 = a.history.capacity
  length : readLE a.readByte (descriptor a cap + 16) 8 = a.history.entries.length
  entries : ∀ i (hi : i < a.history.entries.length),
    entryAt a.readByte (payload a.historyBlock + 24 * i) = a.history.entries[i]

/-- Copy the complete entry bytes, including reserved bits and the
non-eliciting marker. Read the retained suffix from the pre-call snapshot
even when the source and destination overlap. -/
def compact (a : Input) (m : Bytes) (dest : Nat) : Bytes := fun i =>
  if dest ≤ i ∧ i < dest + 24*(retained a).length
  then a.readByte (keptStart a + (i-dest)) else m i

def publish (m : Bytes) (atByte dest cap n : Nat) :=
  (Write.mk (atByte+16) 8 n).apply ((Write.mk (atByte+8) 8 cap).apply
    ((Write.mk atByte 8 dest).apply m))

def stage (a : Input) (cap : Nat) (m : Bytes) (out : Option Extent) (size : Nat) :=
  publish (compact a m (payload out)) (descriptor a cap) (payload out) size (retained a).length

def blockFor (a : Input) (base want : Nat) : Extent :=
  ⟨a.heap.start + base,blockBytes want⟩

def acquired (a : Input) (cap base want : Nat) :=
  stage a cap ((HeapAlloc.result a.readByte (requestBytes a)).after a.readByte)
    (some (blockFor a base want)) (payloadCapacity want)

def pressure (a : Input) := a.history.capacity < a.history.entries.length + a.requestSlots

/-- A successful replacement holds both allocations until after descriptor
publication. Release is a separate application of the heap reference. -/
inductive Transaction {a : Input} (l : Layout a) : Option Nat → Result → Prop
  | spare (room : ¬ pressure a) :
      Transaction l none ⟨0,a.history,a.historyBlock,a.readByte⟩
  | compacted (tight : pressure a) (room : ¬ needsReplacement a) :
      Transaction l none ⟨0,⟨a.history.capacity,retained a⟩,a.historyBlock,
        stage a l.cap a.readByte a.historyBlock a.history.capacity⟩
  | failed (need : needsReplacement a) (full : selection l.resources = none) :
      Transaction l none ⟨1,a.history,a.historyBlock,a.readByte⟩
  | replaced {base want order : Nat} (need : needsReplacement a)
      (ok : selection l.resources = some (want,order,base))
      (heap : Heap (acquired a l.cap base want) a.bytes)
      (shape : heap.start = l.resources.heap.start ∧ heap.top = l.resources.heap.top)
      (old : payload a.historyBlock = 0 ∨ ∃ b, HeapFree.allocatedBlock heap (payload a.historyBlock) = some b) :
      Transaction l (some want) ⟨0,⟨payloadCapacity want,retained a⟩,some (blockFor a base want),
        HeapFree.after heap (payload a.historyBlock)⟩

structure Encodes (m : Bytes) (p : Nat) (out : Option Extent) (h : History) : Prop where
  offset : readLE m p 8 = payload out
  room : readLE m (p+8) 8 = h.capacity
  length : readLE m (p+16) 8 = h.entries.length
  entries : ∀ i (hi : i < h.entries.length), entryAt m (payload out + 24*i) = h.entries[i]

def Live {m : Bytes} {n : Nat} (h : Heap m n) (offset : Nat) :=
  ∃ b, HeapFree.allocatedBlock h offset = some b

def Ownership (l : Layout a) (k : Option Nat) (r : Result) : Prop :=
  ∃ h : Heap r.bytes a.bytes,
    h.start = l.resources.heap.start ∧ h.top = l.resources.heap.top ∧
    ∀ p, Live h p ↔ match k with
      | none => Live l.resources.heap p
      | some _ => p ≠ payload a.historyBlock ∧
          (p = payload r.block ∨ Live l.resources.heap p)

structure Outcome (l : Layout a) (k : Option Nat) (r : Result) : Prop where
  effect : Transaction l k r
  choice : AllocationChoice a k
  result : ValueResult a k r
  rollback : r.status ≠ 0 → r.status = 1 ∧ ByteRollback a r
  decoded : Encodes r.bytes (descriptor a l.cap) r.block r.history
  owners : Ownership l k r

end Quic.HistoryReserve.Registered
