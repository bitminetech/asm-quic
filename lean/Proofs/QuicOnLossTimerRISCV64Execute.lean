import Proofs.QuicOnLossTimerRISCV64Complete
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
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


variable {z : Environment a} {r : SentRing}

theorem packProbe (h : Available .linuxRV a.b (original a) (.probe q r))
    (first : Walk a (children a z) (firstPart a z) a.initial s)
    (ei eh ea : PeriodEvents) (eu : UnackedEvents) (te : TimerEvents) (v : RAMMachine)
    (evidence : ProbeResult a z q r ei eh ea eu te)
    (tail : Walk a (children a z) (probePart a z ei eh ea eu te) s v)
    (done : Done 0 a (rearmed a.b (probed a.b (original a) q r)) v) :
    ∃ es t, Completed a z (.probe q r) es t :=
  ⟨firstPart a z ++ probePart a z ei eh ea eu te,v,first.append tail,⟨_,done⟩,probeOutcome h done,
    .probe evidence⟩

theorem pullProbe {C : Prop}
    (P : Space → PeriodEvents → Prop) (R : UnackedEvents → Prop) (T : TimerEvents → Prop)
    (W : PeriodEvents → PeriodEvents → PeriodEvents → UnackedEvents → TimerEvents → RAMMachine → Prop)
    (D : RAMMachine → Prop)
    (G : Space → PeriodEvents → Prop) (lift : ∀ q es, P q es → G q es)
    (H : PeriodEvents → PeriodEvents → PeriodEvents → UnackedEvents → TimerEvents → Prop)
    (evidence : ∀ ei eh ea eu te, G .initial ei → G .handshake eh → G .application ea →
      R eu → T te → H ei eh ea eu te)
    (conclude : ∀ ei eh ea eu te t, H ei eh ea eu te → W ei eh ea eu te t → D t → C)
    (run : ∃ ei eh ea eu te t, P .initial ei ∧ P .handshake eh ∧ P .application ea ∧
      R eu ∧ T te ∧ W ei eh ea eu te t ∧ D t) : C := by
  obtain ⟨ei,eh,ea,eu,te,t,fi,fh,fa,rewind,timer,tail,done⟩ := run
  exact conclude ei eh ea eu te t (evidence ei eh ea eu te (lift _ _ fi) (lift _ _ fh) (lift _ _ fa) rewind timer) tail done

theorem invokeProbe (e : Loaded load a) (z : Environment a)
    (h : Available .linuxRV a.b (original a) (.probe (chosenProbe a) r))
    (walk : Walk a (children a z) (firstPart a z) a.initial s)
    (ready : Scan a s 122 3 none) :
    ∃ es t, Completed a z (.probe (chosenProbe a) r) es t :=
  pullProbe (ProbeTrace a) (RewindTrace a z.unacked (chosenProbe a) r)
    (TimerEventsFor a .probe (probed a.b (original a) (chosenProbe a) r))
    (fun ei eh ea eu te => Walk a (children a z) (probePart a z ei eh ea eu te) s)
    (Done 0 a (rearmed a.b (probed a.b (original a) (chosenProbe a) r)))
    (PeriodCase a) (classifyPeriod a) (ProbeResult a z (chosenProbe a) r)
    (fun _ _ _ _ _ => ProbeResult.mk rfl) (packProbe (z := z) h walk)
    (probeReturn e z.space (spaceSupport a z) z.period (periodSupport a z)
      z.unacked (unackedSupport a z) z.probeImage (timerSupport a z) h.resources ready)

theorem runProbe (e : Loaded load a) (z : Environment a)
    (h : Available .linuxRV a.b (original a) (.probe q r)) :
    ∃ es t, Completed a z (.probe q r) es t := by
  obtain ⟨no,sel⟩ := selectedProbe h
  obtain ⟨s,walk,ready,_⟩ := chooseBranch e z.space (spaceSupport a z) h.offset
  rw [no,if_pos rfl] at ready
  have key : Available .linuxRV a.b (original a) (.probe (chosenProbe a) r) := by rw [sel];exact h
  rw [← sel]
  exact invokeProbe e z key walk ready

theorem executeHandler (e : Loaded load a) (z : Environment a) {job : Work}
    (h : Available .linuxRV a.b (original a) job) : ∃ es t, Completed a z job es t := by
  cases job with
  | loss q x ring => exact runLoss e z h
  | probe q sent => exact runProbe e z h

end Quic.OnLossTimer.RISCV64
