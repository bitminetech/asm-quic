import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveBounds

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}


open Quic.HeapFree Quic.StreamDropRx

theorem survives {m : Bytes} {n off : Nat} {x : Extent} (h : Heap m n)
    (valid : off = 0 ∨ Live h off)
    (owned : ∃ b ∈ h.blocks, b.free = false ∧ x = blockExtent h.start b)
    (diff : x.start + 16 ≠ off) (p : Nat) (lo : x.start ≤ p) (hi : p+8 ≤ x.start+x.bytes) :
    readLE (after h off) p 8 = readLE m p 8 := by
  rcases valid with rfl|⟨b,pick⟩
  · rw [zero_after]
  obtain ⟨c,hc,live,rfl⟩ := owned
  refine release_preserves_other_block _ pick hc live ?_ _ _ ⟨lo,hi⟩
  intro eq
  subst c
  exact diff (allocatedBlock_spec pick).2.2.symm

theorem sentDiff (l : Layout a) : a.sentBlock.start + 16 ≠ payload a.historyBlock := by
  have b := (historySpace l).2
  have t := l.trailer
  cases old : a.historyBlock with
  | none => change _ ≠ 0;omega
  | some x =>
    rw [old] at b
    obtain ⟨sep,space⟩ := b
    unfold Extent.Disjoint at sep
    change _ ≠ x.start + 16
    omega

theorem replacementDecodes (l : Layout a) (ok : selection l.resources = some (want,order,base)) :
    Encodes (replacement l ok).bytes (descriptor a l.cap)
      (some (blockFor a base want)) ⟨payloadCapacity want,retained a⟩ := by
  have enc := acquiredDecodes l ok
  have des := survives (stagedHeap l ok) (previous l ok) (x := a.sentBlock) (by
    obtain ⟨b,hb,live,eq⟩ := l.resources.owned _ List.mem_cons_self
    exact ⟨b,Carve.retained _ ok hb live,live,eq⟩) (sentDiff l)
  have t := l.trailer
  refine ⟨(des _ (by unfold descriptor;omega) (by unfold descriptor;omega)).trans enc.offset,
    (des _ (by unfold descriptor;omega) (by unfold descriptor;omega)).trans enc.room,
    (des _ (by unfold descriptor;omega) (by unfold descriptor;omega)).trans enc.length,?_⟩
  intro i hi
  have new := survives (stagedHeap l ok) (previous l ok) (x := blockFor a base want) (by
    refine ⟨_,(Carve.current _ ok).1,rfl,?_⟩
    unfold blockFor;rw [l.resources.region];rfl) (newBounds l ok).2.2
  have size : 16 + 24*(retained a).length ≤ (blockFor a base want).bytes := by
    have := (available l.resources ok).2.2.1
    change 16 + 24 * (a.requestSlots + (retained a).length) ≤ 2^want at this
    change _ ≤ 2^want
    omega
  change i < (retained a).length at hi
  refine Eq.trans ?_ (enc.entries i hi)
  let p := (blockFor a base want).start + 16 + 24*i
  have first := new p (by unfold p;omega) (by unfold p;omega)
  have second := new (p+8) (by unfold p;omega) (by unfold p;omega)
  have third := new (p+16) (by unfold p;omega) (by unfold p;omega)
  change entryAt (after (stagedHeap l ok) (payload a.historyBlock)) p =
    entryAt (acquired a l.cap base want) p
  unfold entryAt
  rw [first,second,third]

theorem certified {l : Layout a} {k : Option Nat} {r : Result} (run : Transaction l k r)
    (dec : Encodes r.bytes (descriptor a l.cap) r.block r.history)
    (own : Ownership l k r) : Outcome l k r :=
  ⟨run,run.correct.1,run.correct.2,run.rollback,dec,own⟩

theorem unchangedOutcome (l : Layout a) {status : Nat}
    (run : Transaction l none ⟨status,a.history,a.historyBlock,a.readByte⟩) :
    Outcome l none ⟨status,a.history,a.historyBlock,a.readByte⟩ :=
  certified run ⟨l.offset,l.room,l.length,l.entries⟩ ⟨l.resources.heap,rfl,rfl,fun _ => Iff.rfl⟩

theorem compactedOutcome (l : Layout a) (full : pressure a) (fits : ¬ needsReplacement a) :
    Outcome l none ⟨0,⟨a.history.capacity,retained a⟩,a.historyBlock,
      stage a l.cap a.readByte a.historyBlock a.history.capacity⟩ :=
  certified (.compacted full fits) (compactedDecodes l) ⟨compactedHeap l,rfl,rfl,fun _ => Iff.rfl⟩

theorem replacementOutcome (l : Layout a) (ok : selection l.resources = some (want,order,base))
    (need : needsReplacement a) : Outcome l (some want) (replacement l ok) :=
  certified (replaceTransaction l ok need) (replacementDecodes l ok) (releasedLive l ok)

theorem outcomes (l : Layout a) : ∃ k r, Outcome l k r := by
  by_cases full : pressure a
  · by_cases need : needsReplacement a
    · cases ok : selection l.resources with
      | none => exact ⟨_,_,unchangedOutcome l (.failed need ok)⟩
      | some val =>
        obtain ⟨want,order,base⟩ := val
        exact ⟨_,_,replacementOutcome l ok need⟩
    · exact ⟨_,_,compactedOutcome l full need⟩
  · exact ⟨_,_,unchangedOutcome l (.spare full)⟩

end Quic.HistoryReserve.Registered
