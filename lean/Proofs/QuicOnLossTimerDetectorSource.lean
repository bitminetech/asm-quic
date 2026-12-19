import Proofs.QuicOnLossTimerDetectorArgs

namespace Quic.DetectLoss.Registered
open Quic.HeapAlloc (Bytes)
open Quic.RecordGone (Same putWord)

variable {size c k : Nat} {x : Expected.Input} {m n out : Bytes}

theorem source_reset (same : Same size m n)
    (reset : Same size out (putWord m (timerOffset c x) timerNone)) :
    Same size out (putWord n (timerOffset c x) timerNone) := by
  intro i hi
  rw [reset i hi]
  simp only [putWord,same i hi]

theorem Progress.source (h : Progress size c x m k out) (same : Same size m n) :
    Progress size c x n k out := by
  induction h with
  | reset eff => exact .reset (source_reset same eff)
  | keep _ atSlot kept eff ih => exact .keep ih atSlot kept eff
  | remove _ atSlot lost args eff ih => exact .remove ih atSlot lost args eff

theorem Effect.source (h : Effect size c x m out) (same : Same size m n) :
    Effect size c x n out := by
  unfold Effect at h ⊢
  by_cases valid : x.space ≤ 2 <;> simp only [valid, if_true, if_false] at h ⊢
  · by_cases absent : x.largestAcked = none <;> simp only [absent, if_true, if_false] at h ⊢
    · exact source_reset same h
    · obtain ⟨scanned,reduced,scan,cc,pc,value⟩ := h
      exact ⟨scanned,reduced,scan.source same,cc,pc,value⟩
  · exact fun i hi => (h i hi).trans (same i hi)

end Quic.DetectLoss.Registered
