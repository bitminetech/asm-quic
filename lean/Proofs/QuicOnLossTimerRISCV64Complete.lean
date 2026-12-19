import Proofs.QuicOnLossTimerRISCV64Support
import Proofs.QuicOnLossTimerRISCV64Engine
import Proofs.QuicOnLossTimerRoute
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
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {z : Environment a} {job : Work} {es : List (Observation CallLog)}

def firstPart (a : Invocation) (z : Environment a) : List (Observation CallLog) :=
  startLog (c := children a z) CallLog.space a

def lossPart (a : Invocation) (z : Environment a) (de : DetectLog) (ty : TidyLog) (te : TimerEvents) :
    List (Observation CallLog) :=
  lossLog (c := children a z) CallLog.detect CallLog.tidy CallLog.timer a.b de ty te

def probePart (a : Invocation) (z : Environment a) (ei eh ea : PeriodEvents) (eu : UnackedEvents)
    (te : TimerEvents) : List (Observation CallLog) :=
  probeLog (c := children a z) CallLog.space CallLog.period CallLog.unacked CallLog.timer a ei eh ea eu te

inductive PeriodCase (a : Invocation) (q : Space) (es : PeriodEvents) : Prop where
  | skip (no : excluded a q) (empty : es = []) : PeriodCase a q es
  | invoke (yes : ¬ excluded a q) (run : PeriodEventsFor a q es) : PeriodCase a q es

theorem classifyPeriod (a : Invocation) (q : Space) (es : PeriodEvents) :
    ProbeTrace a q es → PeriodCase a q es := by
  unfold ProbeTrace
  split
  · exact PeriodCase.skip (by assumption)
  · exact PeriodCase.invoke (by assumption)

structure ProbeResult (a : Invocation) (z : Environment a) (q : Space) (r : SentRing)
    (ei eh ea : PeriodEvents) (eu : UnackedEvents) (te : TimerEvents) : Prop where
  selected : chosenProbe a = q
  fi : PeriodCase a .initial ei
  fh : PeriodCase a .handshake eh
  fa : PeriodCase a .application ea
  rewind : RewindTrace a z.unacked q r eu
  timer : TimerEventsFor a .probe (probed a.b (original a) q r) te

inductive History (a : Invocation) (z : Environment a) : Work → List (Observation CallLog) → Prop where
  | loss {q : Space} {x : DetectLoss.Expected.Input} {r : Ring} {m : Bytes} {de : DetectLog} {te : TimerEvents}
      (result : LossResult a z.detect q x r m de te) :
      History a z (.loss q x r) (firstPart a z ++
        lossPart a z de (tidyTrace a.b r x.occupied.length m .linuxRV) te)
  | probe {q : Space} {r : SentRing} {ei eh ea : PeriodEvents} {eu : UnackedEvents} {te : TimerEvents}
      (result : ProbeResult a z q r ei eh ea eu te) :
      History a z (.probe q r) (firstPart a z ++ probePart a z ei eh ea eu te)

structure Completed (a : Invocation) (z : Environment a) (job : Work) (es : List (Observation CallLog)) (t : RAMMachine) : Prop where
  walk : Walk a (children a z) es a.initial t
  saved : ∃ m, Done 0 a m t
  reported : outcome a.b (original a) (bytes a t) job
  history : History a z job es

theorem Completed.returned (e : Loaded load a) (h : Completed a z job es t) :
    First engine .linuxRV a.b (children a z) a.initial t ∧
    ∀ u, First engine .linuxRV a.b (children a z) a.initial u → t = u := by
  obtain ⟨_,done⟩ := h.saved
  exact h.walk.complete e.geometry.separate deterministic done.pc

theorem runLoss (e : Loaded load a) (z : Environment a) {x : DetectLoss.Expected.Input} {r : Ring}
    (h : Available .linuxRV a.b (original a) (.loss q x r)) :
    ∃ es t, Completed a z (.loss q x r) es t := by
  obtain ⟨s,walk,ready,kept⟩ := chooseBranch e z.space (spaceSupport a z) h.offset
  rw [selectedLoss h,if_neg (by simp)] at ready
  obtain ⟨data⟩ := (show Nonempty (LossInput .linuxRV a.b q x r (original a)) from h.resources)
  obtain ⟨m,de,te,t,result,tail,done⟩ := fullLoss e z.detect (detectorSupport a z)
    z.tidy (tidySupport a z) z.lossImage (timerSupport a z) data kept ready
  exact ⟨_,t,walk.append tail,⟨_,done⟩,lossOutcome h result done,.loss result⟩

end Quic.OnLossTimer.RISCV64
