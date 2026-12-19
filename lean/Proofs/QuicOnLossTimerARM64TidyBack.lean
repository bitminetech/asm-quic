import Proofs.QuicOnLossTimerARM64TidyMemory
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
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {m : Bytes}

theorem TidyStart.executeTidy (h : TidyStart a r n m s) (e : Loaded load a) (z : TidyEnv a)
    (c : DetectSaved a s) :
    let es := tidyTrace a.b r n m os.profile
    ∃ t, tidyReturn (a.b.child .tidy) (a.b.resume os.profile 2) es s t ∧
      es.length ≤ 13*n + 15 ∧ AfterTidy a t 144 (trimmedState a.b r n m) := by
  intro es
  have grant := h.admitEntry e z
  obtain ⟨events,t,fetched,pc,running,_,data,sp,keep,vec,_,bound,_,_,trace⟩ :=
    Quic.RingTidy.ARM64.trace_execution _ _ grant
  obtain ⟨fr,bank,view⟩ := h.stored e c data
  have dest := pc.trans h.link
  have same : events = es := trace.trans (h.trace e)
  rw [same] at fetched bound
  rw [(h.dimensions e).2.2] at bound

  refine ⟨t,⟨fetched,dest,fun v hit => tidyFirst e z v hit⟩,by omega,
    ⟨⟨⟨dest.trans (resume2 _ _),running,fr⟩,(sp.trans h.sp).trans (frame_eq _ os).symm,
      bank,vec.trans c.vector,⟨(keep 18 (by decide)).trans c.reserved.1,rfl⟩,
      (keep 25 (by decide)).trans c.x25,(keep 26 (by decide)).trans c.x26,
      (keep 27 (by decide)).trans c.x27,(keep 28 (by decide)).trans c.x28⟩,
    view,(keep 24 (by decide)).trans c.state,(keep 19 (by decide)).trans c.conn⟩⟩

end Quic.OnLossTimer.ARM64
