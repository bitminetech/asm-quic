import Proofs.QuicOnAckARM64DetectCode

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

theorem AtDetect.loaded (h : AtDetect a m slots v s) (e : Loaded l a)
    (code : DetectImage a)
    {b : DetectLoss.Machine.ARM64.Invocation os} (ctx : DetectContext a s b) :
    DetectLoss.Machine.ARM64.Loaded (a.calls (Call.detect.index os.profile)) b := by
  have g := e.geometry
  have geo := detectGeometry g code.installed
  have dest := Call.detect.target e.located
  have ret : resume a.b .detect = DetectLoss.Registered.continuation (a.calls (Call.detect.index os.profile)) := resume_eq e .detect
  have align := g.nested_aligned
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,← dest];exact h.pc
  · rw [ctx.initial];exact h.live
  · rw [ctx.storage,ctx.initial];exact h.incoming e
  · rw [ctx.initial,← ret];exact h.link
  · rw [ctx.initial];exact h.image e code
  · rw [ctx.storage];exact geo
  · rw [ctx.initial,h.sp];cases os <;> exact align
  · rw [ctx.storage,ctx.initial]
    exact fun v n hit => Framed.read e h.frame v n (detectRead g hit)
  · rw [ctx.storage,ctx.initial]
    exact fun v n hit => Framed.write e h.frame v n (detectWrite g hit)

end Quic.OnAck.ARM64
