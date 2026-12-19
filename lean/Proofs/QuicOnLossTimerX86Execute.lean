import Proofs.QuicOnLossTimerX86Complete
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 350000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


variable {z : Environment a} {r : SentRing}

theorem packProbe (h : Available os.profile a.b (original a) (.probe q r))
    (first : Walk a (children a z) (firstPart a z) a.initial s)
    (ei eh ea : PeriodEvents) (eu : UnackedEvents) (te : TimerEvents) (v : Cpu)
    (evidence : ProbeResult a z q r ei eh ea eu te)
    (tail : Walk a (children a z) (probePart a z ei eh ea eu te) s v)
    (done : Done 0 a (rearmed a.b (probed a.b (original a) q r)) v) :
    ∃ es t, Completed a z (.probe q r) es t :=
  ⟨firstPart a z ++ probePart a z ei eh ea eu te,v,first.append tail,⟨_,done⟩,probeOutcome h done,
    .probe evidence⟩

theorem pullProbe {C : Prop}
    (P : Space → PeriodEvents → Prop) (R : UnackedEvents → Prop) (T : TimerEvents → Prop)
    (W : PeriodEvents → PeriodEvents → PeriodEvents → UnackedEvents → TimerEvents → Cpu → Prop)
    (D : Cpu → Prop)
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
    (h : Available os.profile a.b (original a) (.probe (chosenProbe a) r))
    (walk : Walk a (children a z) (firstPart a z) a.initial s)
    (ready : Scan a s 159 3 none) :
    ∃ es t, Completed a z (.probe (chosenProbe a) r) es t :=
  pullProbe (ProbeTrace a) (RewindTrace a (chosenProbe a) r)
    (TimerEventsFor a .probe (probed a.b (original a) (chosenProbe a) r))
    (fun ei eh ea eu te => Walk a (children a z) (probePart a z ei eh ea eu te) s)
    (Done 0 a (rearmed a.b (probed a.b (original a) (chosenProbe a) r)))
    (PeriodCase a) (classifyPeriod a) (ProbeResult a z (chosenProbe a) r)
    (fun _ _ _ _ _ => ProbeResult.mk rfl) (packProbe (z := z) h walk)
    (probeReturn e z.space (spaceSupport a z) z.period (periodSupport a z)
      z.unacked (unackedSupport a z) z.probeImage (timerSupport a z) z.timerEntry h.resources ready)

theorem runProbe (e : Loaded load a) (z : Environment a)
    (h : Available os.profile a.b (original a) (.probe q r)) :
    ∃ es t, Completed a z (.probe q r) es t := by
  obtain ⟨no,sel⟩ := selectedProbe h
  obtain ⟨s,walk,ready⟩ := chooseBranch e z.space (spaceSupport a z) h.offset
  rw [no,if_pos rfl] at ready
  have key : Available os.profile a.b (original a) (.probe (chosenProbe a) r) := by rw [sel];exact h
  rw [← sel]
  exact invokeProbe e z key walk ready

theorem executeHandler (e : Loaded load a) (z : Environment a) {job : Work}
    (h : Available os.profile a.b (original a) job) : ∃ es t, Completed a z job es t := by
  cases job with
  | loss q x ring => exact runLoss e z h
  | probe q sent => exact runProbe e z h

end Quic.OnLossTimer.X86_64
