import Proofs.QuicOnLossTimerARM64LossPrivacy
import Proofs.QuicOnLossTimerARM64ProbePrivacy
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
theorem History.sameTrace {other : Load os.profile} (e : Loaded load a) (g : Loaded other d)
    {job next : Work} {es fs : List (Observation CallLog)}
    (left : History a z job es) (right : History d w next fs)
    (pub : branchPublic os.profile a.b d.b (original a) (original d)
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

end Quic.OnLossTimer.ARM64
