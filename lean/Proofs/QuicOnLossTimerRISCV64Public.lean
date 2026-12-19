import Proofs.QuicOnLossTimerRISCV64Budget
import Proofs.QuicOnLossTimerRISCV64Execute
import Expected.QuicOnLossTimerPublic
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
theorem snapshot_eq : timers a.b (original a) = timers d.b (original d) := by
  rw [← refInputs,← refInputs]
  exact ctrl.recovery

include ctrl in
theorem skip_eq (f : Space) : excluded a f ↔ excluded d f := by
  unfold excluded flight flags
  rw [snapshot_eq ctrl]

include ctrl in
theorem first_eq (z : Environment a) (w : Environment d) : firstPart a z = firstPart d w := by
  have same : times a = times d := by
    funext f
    simp only [times,lossTime,snapshot_eq ctrl]
  simp only [firstPart,startLog,lossScanLog,turnLog,lookupLog,pnTrace,same,ctrl.buffers]
  <;> rfl

include ctrl in
theorem loss_eq (z : Environment a) (w : Environment d) (de : DetectLog) (ty : TidyLog) (te : TimerEvents) :
    lossPart a z de ty te = lossPart d w de ty te := by
  simp only [lossPart,lossLog,detectLog,tidyLog,lossRearmLog,ctrl.buffers]
  <;> rfl

include ctrl in
theorem probe_eq (z : Environment a) (w : Environment d) (ei eh ea : PeriodEvents)
    (eu : UnackedEvents) (te : TimerEvents) :
    probePart a z ei eh ea eu te = probePart d w ei eh ea eu te := by
  have hs : handshakeFlags a = handshakeFlags d := ctrl.handshake
  have ct : oldCount a.b (original a) = oldCount d.b (original d) := ctrl.count
  have fl : flight a = flight d := by funext f; unfold flight; rw [snapshot_eq ctrl]
  have fg : flags a = flags d := by unfold flags; rw [snapshot_eq ctrl]
  have pd : periodResult a = periodResult d := by
    funext x
    unfold periodResult periodWords
    rw [snapshot_eq ctrl]
  have sc : schedule a = schedule d := by unfold schedule; rw [snapshot_eq ctrl]
  have st : sentAt a = sentAt d := by funext f; unfold sentAt; rw [snapshot_eq ctrl]
  have du : probeDuration a = probeDuration d := by
    funext f
    unfold probeDuration
    rw [snapshot_eq ctrl]
  simp only [probePart,probeLog,fullProbeLog,probeScanLog,probeTurnLog,probeBodyLog,
    lookupLog,pnTrace,gateLog,eligibleLog,periodPath,periodReceive,deadlineLog,finishLog,
    selectedPath,pickPath,keyPath,probeSpace,postLog,rewindPath,unackedPath,countLog,probeRearmLog,
    pd,sc,skip_eq ctrl,fl,fg,st,du,hs,ct]
  simp only [ctrl.buffers]
  <;> rfl

end Quic.OnLossTimer.RISCV64
