import Proofs.QuicOnLossTimerRISCV64Public
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


variable {d : Invocation} {z : Environment a} {w : Environment d}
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
      obtain ⟨_,_,_,_,_,_,_,l⟩ := l
      obtain ⟨_,_,_,_,_,_,_,r⟩ := r
      have key : periodKey .linuxRV a.b (periodWords a.b (original a) q.id) =
          periodKey .linuxRV d.b (periodWords d.b (original d) q.id) := by
        unfold periodWords
        rw [snapshot_eq ctrl,ctrl.buffers]
      rw [key] at l
      exact report_same PTOPeriodUncapped.RISCV64.linux_baseline_equal l r

theorem rewind_eq {es fs : UnackedEvents} {r v : SentRing}
    (h : RewindTrace a z.unacked q r es)
    (k : RewindTrace d w.unacked q v fs)
    (key : q ≠ .application → unackedKey a q r = unackedKey d q v) : es = fs := by
  unfold RewindTrace at h k
  split at h <;> rename_i test
  · rw [if_pos test] at k
    exact h.trans k.symm
  · rw [if_neg test] at k
    obtain ⟨_,_,_,_,l⟩ := h
    obtain ⟨_,_,_,_,r'⟩ := k
    exact unacked_equal.publicControlAndAddresses _ _ _ _ _ _ _ _ l.entry r'.entry l.run r'.run
      (l.view.trans ((key test).trans r'.view.symm))

end Quic.OnLossTimer.RISCV64
