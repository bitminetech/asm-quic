import Proofs.QuicFramesOutX86AtAck
import Proofs.QuicAckFrameX86Equal

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

theorem AtAck.env (h : AtAck a s) (e : Loaded l a) (z : AckImage a) :
    AckFrame.X86_64.Environment (ackInvocation a z.calls s) := by
  have g := e.geometry
  refine ⟨z.put.valid,?_,?_,?_,z.separate,z.put.executable,?_⟩
  · exact fun v hit code => (z.put.protectedData v code).2.2.2.2 (submem g.ackOut hit)
  · exact fun v hit code => (z.put.protectedData v code).2.2.1 hit
  · exact fun v hit code => (z.put.protectedData v code).2.2.2.2
      (submem (g.ackStack (a.b.entry+236)) hit)
  · intro m eq
    apply z.put.image
    · intro v hv
      exact (eq v hv).trans (h.frame _ (z.put.protectedData v hv).notWritable)

theorem AtAck.entry (h : AtAck a s) (e : Loaded l a) (z : AckImage a) :
    AckFrame.X86_64.Loaded (a.calls (ackSite os.profile)) (ackInvocation a z.calls s) := by
  have g := e.geometry
  have geom := g.ackGeometry z.text (ackLocation a)
  have ret := h.link
  rw [h.sp] at ret
  refine ⟨rfl,z.link,ackLocated e z,geom,h.pc,h.live,h.sp,ret,h.spaceArg,h.request,h.state,
    h.out,h.direction,h.linked e,?_,z.executable,?_,?_,?_⟩
  · intro m eq
    constructor
    intro i hi
    have hit : (ackText os.profile a.b).Contains (a.b.child .ack + BitVec.ofNat 64 i) := by
      apply Quic.StreamOut.Registered.regionByte z.text.valid
      change i < (AckFrame.Registered.fetchImage os.profile).length
      cases os <;> exact hi
    exact (eq _ hit).trans ((h.frame _ (z.text.fixed _ hit).notWritable).trans (z.image i hi))
  · exact (e.executable _ (g.site (d := 236) (by rw [size os];decide))).2
  · intro v hv
    exact (g.ackReadable (r := a.b.entry+236) hv).elim (e.readable v) (z.wire v)
  · exact fun v hv => e.writable v (g.ackWritable (r := a.b.entry+236) hv)

end Quic.FramesOut.X86_64
