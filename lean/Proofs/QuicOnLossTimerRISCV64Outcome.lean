import Proofs.QuicOnLossTimerRISCV64LossEnd
import Proofs.QuicOnLossTimerRISCV64ProbeReturn
import Expected.QuicOnLossTimerRISCV64Guest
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
set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


def selectedBranch (loss : Option Space) (probe : Space) :=
  match loss with
  | some q => Expiry.loss q
  | none => Expiry.probe probe

theorem refChoice (v : SetLossTimer.Recovery) (flags : Address) :
    expiry v flags = selectedBranch (earliest (fun q => (v.space q).lossTime))
      ((earliest (SetLossTimer.RFC9002.flightDeadline v)).getD (antiDeadlock flags)) := by
  unfold expiry selectedBranch
  cases earliest (fun q => (v.space q).lossTime) <;> rfl

theorem refInputs (b : Buffers) (m : Bytes) : recoveryInputs b m = timers b m := by
  have eq : atWord m = wordAt m := rfl
  unfold recoveryInputs timers
  rw [eq]

theorem refTimer (b : Buffers) (m : Bytes) : afterTimer b m = rearmed b m := by
  simp only [afterTimer,refInputs,rearmed,timerValue,rearm,SetLossTimer.RFC9002.reference]

theorem takeLoss (loss : Option Space) (probe q : Space)
    (eq : selectedBranch loss probe = Expiry.loss q) : loss = some q := by
  cases loss <;> cases eq
  rfl

theorem takeProbe (loss : Option Space) (probe q : Space)
    (eq : selectedBranch loss probe = Expiry.probe q) : loss = none ∧ probe = q := by
  cases loss <;> cases eq
  exact ⟨rfl,rfl⟩

theorem reason_eq (a : Invocation) :
    reason a.b (original a) = selectedBranch (earliest (times a)) (chosenProbe a) := by
  rw [reason,refInputs,refChoice]
  unfold times chosenProbe probeSpace schedule handshakeFlags lossTime
  rw [show atWord (original a) = wordAt (original a) from rfl]

theorem selectedLoss {x r} (h : Available .linuxRV a.b (original a) (.loss q x r)) :
    earliest (times a) = some q := by
  exact takeLoss _ (chosenProbe a) _ ((reason_eq a).symm.trans h.selected)

theorem selectedProbe {r} (h : Available .linuxRV a.b (original a) (.probe q r)) :
    earliest (times a) = none ∧ chosenProbe a = q := by
  exact takeProbe _ _ _ ((reason_eq a).symm.trans h.selected)

theorem lossOutcome {x r m} (h : Available .linuxRV a.b (original a) (.loss q x r))
    {z : DetectEnv a} {de te} (result : LossResult a z q x r m de te)
    (done : Done 0 a (rearmed a.b (trimmedState a.b r x.occupied.length m)) t) :
    outcome a.b (original a) (bytes a t) (.loss q x r) :=
  by
    refine ⟨h.selected,?_⟩
    rw [transitions]
    refine ⟨m,⟨result.effect,result.ring⟩,?_⟩
    rw [refTimer];exact done.view

theorem probeOutcome {r} (h : Available .linuxRV a.b (original a) (.probe q r))
    (done : Done 0 a (rearmed a.b (probed a.b (original a) q r)) t) :
    outcome a.b (original a) (bytes a t) (.probe q r) :=
  by
    refine ⟨h.selected,?_⟩
    rw [transitions,refTimer]
    exact done.view

end Quic.OnLossTimer.RISCV64
