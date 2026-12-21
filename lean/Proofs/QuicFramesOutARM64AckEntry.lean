import Proofs.QuicFramesOutARM64AtAck
import Proofs.QuicAckFrameARM64Equal

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.StreamAdvance.ARM64 (MemoryFrame)

theorem AtAck.env (h : AtAck a s) (e : Loaded l a) (z : AckImage a) :
    AckFrame.ARM64.Environment (ackInvocation a z.calls s) := by
  have g := e.geometry
  refine ⟨z.put.valid,?_,?_,?_,z.separate,z.aligned,?_⟩
  · exact fun v hit code => (z.put.protectedData v code).2.2.2.2 (submem g.ackOut hit)
  · exact fun v hit code => (z.put.protectedData v code).2.2.1 hit
  · exact fun v hit code => (z.put.protectedData v code).2.2.2.2
      (submem (g.ackStack (a.b.entry+212)) hit)
  · intro m eq perm
    apply z.put.image
    · intro v hv
      exact (eq v hv).trans (MemoryFrame.outside h.frame _ (z.put.protectedData v hv).notWritable)
    · exact fun v => (perm v).trans (MemoryFrame.perm h.frame v)

theorem AtAck.entry (h : AtAck a s) (e : Loaded l a) (z : AckImage a) :
    AckFrame.ARM64.Loaded (a.calls (ackSite os.profile)) (ackInvocation a z.calls s) := by
  have g := e.geometry
  have geom := g.ackGeometry z.text (ackLocation a)
  refine ⟨rfl,z.link,ackLocated e z,geom,h.pc,h.live,h.sp,h.link,h.spaceArg,h.request,h.state,
    h.out,h.linked e,?_,?_,?_,?_⟩
  · intro m eq perm
    have im := z.image m
      (fun v hit => (eq v hit).trans (MemoryFrame.outside h.frame v (z.text.fixed v hit).notWritable))
      (fun v => (perm v).trans (MemoryFrame.perm h.frame v))
    exact ⟨im.wrapper,im.linked⟩
  · exact fun v n hit => (MemoryFrame.executable h.frame _ _).trans (z.executable v n hit)
  · intro v n hit
    apply MemoryFrame.readable h.frame
    exact (g.ackReads (r := a.b.entry+212) hit).elim (e.readable v n) (z.wire v n)
  · exact fun v n hit => h.frame.write e v n (g.ackWrites (r := a.b.entry+212) hit)

end Quic.FramesOut.ARM64
