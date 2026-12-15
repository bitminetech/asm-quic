import Proofs.QuicStreamDropRxHeap
import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveStage

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}


open Quic.HeapFree Quic.StreamDropRx

theorem previous (l : Layout a) (ok : selection l.resources = some (want,order,base)) :
    payload a.historyBlock = 0 ∨ ∃ b,
      allocatedBlock (stagedHeap l ok) (payload a.historyBlock) = some b := by
  cases old : a.historyBlock with
  | none => exact .inl rfl
  | some x =>
    obtain ⟨b,member,live,eq⟩ := l.resources.owned x (by simp [old])
    right
    apply (allocations _).mpr
    exact ⟨b,Carve.retained l.resources.heap ok member live,live,by rw [eq];rfl⟩

def replacement (l : Layout a) (ok : selection l.resources = some (want,order,base)) : Result :=
  ⟨0,⟨payloadCapacity want,retained a⟩,some (blockFor a base want),
   after (stagedHeap l ok) (payload a.historyBlock)⟩

theorem replaceTransaction (l : Layout a) (ok : selection l.resources = some (want,order,base))
    (need : needsReplacement a) :
    Transaction l (some want) (replacement l ok) :=
  .replaced need ok _ ⟨rfl,rfl⟩ (previous l ok)

theorem stagedLive (l : Layout a) (ok : selection l.resources = some (want,order,base)) (p : Nat) :
    Live (stagedHeap l ok) p ↔ p = a.heap.start + base + 16 ∨ Live l.resources.heap p := by
  unfold Live
  rw [allocations, allocations,l.resources.region]
  constructor
  · rintro ⟨b,hb,live,eq⟩
    change b ∈ Carve.lower base want ::
      (_ ++ l.resources.heap.blocks.erase (Carve.source base order)) at hb
    rcases List.mem_cons.mp hb with rfl|rest
    · exact .inl eq
    rcases List.mem_append.mp rest with split|old
    · exact False.elim (by
        simp only [Carve.pieces,List.mem_map] at split
        obtain ⟨i,_,rfl⟩ := split
        cases live)
    · exact .inr ⟨b,List.mem_of_mem_erase old,live,eq⟩
  · rintro (eq|⟨b,hb,live,eq⟩)
    · exact ⟨_,(Carve.current l.resources.heap ok).1,rfl,eq⟩
    · exact ⟨_,Carve.retained l.resources.heap ok hb live,live,eq⟩

theorem liveAfter {m : Bytes} {n off : Nat} (h : Heap m n)
    (valid : off = 0 ∨ Live h off) :
    ∃ h' : Heap (after h off) n, h'.start = h.start ∧ h'.top = h.top ∧
      ∀ p, Live h' p ↔ p ≠ off ∧ Live h p := by
  rcases valid with rfl|⟨b,pick⟩
  · rw [zero_after]
    refine ⟨h,rfl,rfl,fun p => ⟨fun hit => ⟨?_,hit⟩,And.right⟩⟩
    obtain ⟨_,_,_,eq⟩ := (allocations h).mp hit
    unfold payloadOffset headerBytes at eq
    omega
  · exact ⟨heapAfterRelease _ pick,rfl,rfl,fun _ => released_allocation _ pick⟩

theorem releasedLive (l : Layout a) (ok : selection l.resources = some (want,order,base)) :
    ∃ h : Heap (replacement l ok).bytes a.bytes,
      h.start = l.resources.heap.start ∧ h.top = l.resources.heap.top ∧
      ∀ p, Live h p ↔ p ≠ payload a.historyBlock ∧
        (p = a.heap.start + base + 16 ∨ Live l.resources.heap p) := by
  obtain ⟨h,start,top,live⟩ := liveAfter (stagedHeap l ok) (previous l ok)
  refine ⟨h,start,top,fun p => ?_⟩
  exact (live p).trans (and_congr_right fun _ => stagedLive l ok p)

end Quic.HistoryReserve.Registered
