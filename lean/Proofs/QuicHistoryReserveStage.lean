import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveResult

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}

variable {m : Bytes} {i : Nat}

def inBody (x : Extent) (i : Nat) := x.start+16 ≤ i ∧ i < x.start+x.bytes

theorem sentBytes (l : Layout a) (range : descriptor a l.cap ≤ i ∧ i < descriptor a l.cap+24) :
    Carve.Owned l.resources.heap i := by
  obtain ⟨b,hb,free,eq⟩ := l.resources.owned a.sentBlock List.mem_cons_self
  have fit := l.trailer
  unfold descriptor at range
  rw [eq] at range fit
  refine ⟨_,hb,free,?_⟩
  simp only [blockExtent,Carve.Payload,headerBytes] at range fit ⊢
  omega

theorem publishChanges {dest cap n whereAt : Nat}
    (ne : publish m whereAt dest cap n i ≠ m i) : whereAt ≤ i ∧ i < whereAt+24 := by
  apply Classical.byContradiction
  intro bad
  apply ne
  unfold publish Write.apply
  simp only [if_neg (show ¬ (whereAt+16 ≤ i ∧ i < whereAt+16+8) by omega),
    if_neg (show ¬ (whereAt+8 ≤ i ∧ i < whereAt+8+8) by omega),
    if_neg (show ¬ (whereAt ≤ i ∧ i < whereAt+8) by omega)]

theorem stageChanges {cap size : Nat} {out : Option Extent}
    (ne : stage a cap m out size i ≠ m i) :
    (descriptor a cap ≤ i ∧ i < descriptor a cap+24) ∨
    (payload out ≤ i ∧ i < payload out + 24*(retained a).length) := by
  by_cases changed : stage a cap m out size i ≠ compact a m (payload out) i
  · exact .inl (publishChanges changed)
  right
  apply Classical.byContradiction
  intro outside
  exact ne ((Classical.not_not.mp changed).trans (if_neg outside))

theorem historySpace (l : Layout a) :
    a.history.entries.length ≤ a.history.capacity ∧
    (match a.historyBlock with
    | none => a.history.capacity = 0
    | some x => x.Disjoint a.sentBlock ∧ 16 + a.history.capacity*24 ≤ x.bytes) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,count,block,_⟩ := l.admitted
  refine ⟨count,?_⟩
  cases e : a.historyBlock <;> rw [e] at block
  · exact block
  · exact ⟨block.2.2.1,block.2.2.2.2⟩

theorem oldBytes (l : Layout a)
    (range : payload a.historyBlock ≤ i ∧ i < payload a.historyBlock + 24*(retained a).length) :
    Carve.Owned l.resources.heap i := by
  obtain ⟨count,block⟩ := historySpace l
  have n := retainedLength a
  cases e : a.historyBlock with
  | none =>
    rw [e] at block
    change a.history.capacity = 0 at block
    omega
  | some x =>
    have old : x ∈ a.sentBlock :: a.historyBlock.toList := by simp [e]
    obtain ⟨b,hb,free,eq⟩ := l.resources.owned _ old
    rw [e,eq] at range block
    have fit : 16 + a.history.capacity*24 ≤ blockBytes b.order := block.2
    refine ⟨b,hb,free,?_⟩
    change l.resources.heap.start + b.offset + 16 ≤ i ∧
      i < l.resources.heap.start+b.offset+16+24*(retained a).length at range
    unfold Carve.Payload headerBytes
    omega

def compactedHeap (l : Layout a) : Heap (stage a l.cap a.readByte a.historyBlock a.history.capacity) a.bytes :=
  Carve.updatePayload l.resources.heap _ fun _ ne =>
    (stageChanges ne).elim (sentBytes l) (oldBytes l)

theorem newBytes (l : Layout a) (ok : selection l.resources = some (want,order,base))
    (range : payload (some (blockFor a base want)) ≤ i ∧
      i < payload (some (blockFor a base want)) + 24*(retained a).length) :
    Carve.Owned (Carve.allocate l.resources.heap ok) i := by
  obtain ⟨hb,_,room⟩ := Carve.current l.resources.heap ok
  refine ⟨_,hb,rfl,?_⟩
  change Carve.Payload l.resources.heap.start (Carve.lower base want) i
  change a.heap.start+base+16 ≤ i ∧ i < a.heap.start+base+16+24*(retained a).length at range
  rw [l.resources.region] at range
  simp only [requestBytes,needed,headerBytes,Carve.Payload,Carve.lower] at range room ⊢
  omega

def stagedHeap (l : Layout a) (ok : selection l.resources = some (want,order,base)) :
    Heap (acquired a l.cap base want) a.bytes :=
  Carve.updatePayload (Carve.allocate l.resources.heap ok) _ (by
    intro i ne
    rcases stageChanges ne with pos|pos
    · obtain ⟨b,hb,live,inside⟩ := sentBytes l pos
      exact ⟨_,Carve.retained _ ok hb live,live,inside⟩
    · exact newBytes l ok pos)

end Quic.HistoryReserve.Registered
