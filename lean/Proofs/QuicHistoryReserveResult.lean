import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveAllocation

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}

theorem retainedLength (a : Input) : (retained a).length ≤ a.history.entries.length :=
  List.length_filter_le _ _

theorem tight (need : needsReplacement a) : pressure a := by
  change a.history.capacity < a.requestSlots + (retained a).length at need
  unfold pressure
  have := retainedLength a
  omega

theorem selectedCapacity (r : Resources a) (ok : selection r = some (want,order,base)) :
    (retained a).length + a.requestSlots ≤ payloadCapacity want := by
  have space := (available r ok).2.2.1
  change 16 + 24 * (a.requestSlots + (retained a).length) ≤ 2^want at space
  unfold payloadCapacity
  omega

theorem largeRequest (l : Layout a) (large : a.heap.bytes < a.requestSlots) :
    selection l.resources = none := by
  cases eq : selection l.resources with
  | none => rfl
  | some found =>
    obtain ⟨k,j,p⟩ := found
    have ch := Carve.choose (h := l.resources.heap) eq
    have space := (available l.resources eq).2.2.1
    change 16 + 24 * (a.requestSlots + (retained a).length) ≤ blockBytes k at space
    have le := block_le_block.mpr (Nat.le_trans ch.le ch.hi)
    rw [l.resources.region] at large
    change blockBytes l.resources.heap.top < a.requestSlots at large
    omega

theorem Transaction.correct {l : Layout a} {r : Result} {k : Option Nat}
    (run : Transaction l k r) : AllocationChoice a k ∧ ValueResult a k r := by
  cases run with
  | spare room =>
    have cap : a.history.entries.length + a.requestSlots ≤ a.history.capacity := Nat.le_of_not_gt room
    exact ⟨fun need => (room (tight need)).elim,by
      simp [ValueResult,reference,reserve,cap]⟩
  | compacted full room =>
    have no : ¬ a.history.entries.length + a.requestSlots ≤ a.history.capacity := Nat.not_le.mpr full
    have fits : (retained a).length + a.requestSlots ≤ a.history.capacity := by
      rw [Nat.add_comm];exact Nat.le_of_not_gt room
    refine ⟨fun need => (room need).elim,?_⟩
    unfold retained at fits
    simp [ValueResult,reference,reserve,no,fits,retained]
  | failed need full =>
    have no : ¬ a.history.entries.length + a.requestSlots ≤ a.history.capacity := Nat.not_le.mpr (tight need)
    have miss : ¬ (retained a).length + a.requestSlots ≤ a.history.capacity := by
      rw [Nat.add_comm];exact Nat.not_le.mpr need
    refine ⟨fun _ => exhausted l.resources full,?_⟩
    unfold retained at miss
    simp [ValueResult,reference,reserve,no,miss,ByteRollback]
  | @replaced base want order need ok heap shape old =>
    have no : ¬ a.history.entries.length + a.requestSlots ≤ a.history.capacity := Nat.not_le.mpr (tight need)
    have miss : ¬ (retained a).length + a.requestSlots ≤ a.history.capacity := by
      rw [Nat.add_comm];exact Nat.not_le.mpr need
    have fits := selectedCapacity l.resources ok
    have ref : reference a (some want) = some ⟨payloadCapacity want,retained a⟩ := by
      unfold retained at miss fits
      simp [reference,reserve,no,miss,fits,retained]
    refine ⟨⟨need,available l.resources ok⟩,?_⟩
    rw [ValueResult,ref]
    refine ⟨rfl,rfl,fits,blockFor a base want,rfl,?_⟩
    have eq : blockFor a base want = blockExtent l.resources.heap.start (Carve.lower base want) := by
      unfold blockFor
      rw [l.resources.region];rfl
    rw [eq]
    exact allocation _ ok

theorem Transaction.rollback {l : Layout a} {r : Result} {k : Option Nat}
    (run : Transaction l k r) (failure : r.status ≠ 0) : r.status = 1 ∧ ByteRollback a r := by
  have result := run.correct.2
  unfold ValueResult at result
  split at result
  · exact result
  · exact False.elim (failure result.1)

end Quic.HistoryReserve.Registered
