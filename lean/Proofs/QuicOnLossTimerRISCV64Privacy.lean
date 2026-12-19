import Proofs.QuicOnLossTimerRISCV64LossPrivacy
import Proofs.QuicOnLossTimerRISCV64ProbePrivacy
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
theorem History.sameTrace {other : Load .linuxRV} (e : Loaded load a) (g : Loaded other d)
    {job next : Work} {es fs : List (Observation CallLog)}
    (left : History a z job es) (right : History d w next fs)
    (pub : branchPublic .linuxRV a.b d.b (original a) (original d)
      (unackedKey a) (unackedKey d) job next) : es = fs := by
  cases left with
  | @loss q x r m de te l =>
    cases right with
    | probe _ => exact False.elim pub
    | @loss f y v n df tf h =>
      rw [branchPublic] at pub
      obtain ⟨rfl,p⟩ := pub
      have l' : afterDetection a.b (original a) x r m := ⟨l.effect,l.ring⟩
      have h' : afterDetection d.b (original d) y v n := ⟨h.effect,h.ring⟩
      rw [first_eq ctrl z w,loss_eq ctrl z w,detect_eq e g l.detect h.detect p,
        trim_eq ctrl l' h' p,TimerEventsFor.unique l.timer h.timer ctrl.buffers (p.timer m n l' h')]
  | @probe q r ei eh ea eu te l =>
    cases right with
    | loss _ => exact False.elim pub
    | @probe f v fi fh fa fu tf h =>
      rw [branchPublic] at pub
      obtain ⟨rfl,key,timer⟩ := pub
      rw [first_eq ctrl z w,probe_eq ctrl z w,period_eq ctrl l.fi h.fi,
        period_eq ctrl l.fh h.fh,period_eq ctrl l.fa h.fa,
        rewind_eq l.rewind h.rewind key,TimerEventsFor.unique l.timer h.timer ctrl.buffers timer]

end Quic.OnLossTimer.RISCV64
