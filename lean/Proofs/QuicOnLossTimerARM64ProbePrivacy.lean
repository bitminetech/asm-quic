import Proofs.QuicOnLossTimerARM64Public
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


variable {d : Invocation os} {z : Environment a} {w : Environment d}
  (ctrl : Control a.b d.b (original a) (original d))

include ctrl in
theorem period_eq {es fs : PeriodEvents} (h : PeriodCase a q es)
    (k : PeriodCase d q fs) : es = fs := by
  have cond := skip_eq ctrl q
  cases h with
  | skip no empty =>
    cases k with
    | skip _ other => exact empty.trans other.symm
    | invoke yes _ => exact False.elim (yes (cond.mp no))
  | invoke yes call =>
    cases k with
    | skip no _ => exact False.elim (yes (cond.mpr no))
    | invoke _ call' =>
      obtain ⟨_,_,l⟩ := call
      obtain ⟨_,_,r⟩ := call'
      unfold PeriodLog at l r
      have key : periodKey os.profile a.b (periodWords a.b (original a) q.id) =
          periodKey os.profile d.b (periodWords d.b (original d) q.id) := by
        unfold periodWords
        rw [snapshot_eq ctrl,ctrl.buffers]
      rw [key] at l
      exact report_same (period_equal os) l r

theorem rewind_eq {es fs : UnackedEvents} {r v : SentRing}
    (h : RewindTrace a q r es)
    (k : RewindTrace d q v fs)
    (key : q ≠ .application → unackedKey a q r = unackedKey d q v) : es = fs := by
  unfold RewindTrace at h k
  split at h <;> rename_i test
  · rw [if_pos test] at k
    exact h.trans k.symm
  · rw [if_neg test] at k
    obtain ⟨_,_,_,_,l⟩ := h
    obtain ⟨_,_,_,_,r'⟩ := k
    exact (unacked_equal os).publicControlAndAddresses _ _ _ _ _ _ _ _ l.entry r'.entry l.run r'.run
      (l.view.trans ((key test).trans r'.view.symm))

end Quic.OnLossTimer.ARM64
