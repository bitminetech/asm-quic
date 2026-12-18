import Proofs.QuicFrameCloseARM64Choose

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


def shiftLog (p : Buffers) : List Event :=
  [⟨p.entry + 100, 4, []⟩]

theorem shift (e : Loaded load a) (c : Control a (marked a.b (original a)) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 100)
    (state : reg s 0 = a.b.state)
    (now : reg s 1 = a.b.now) :
    ∃ t, Runs a (shiftLog (buffers a)) s t ∧ Control a (marked a.b (original a)) t ∧
      t.mem = s.mem ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 104 ∧
      reg t 0 = a.b.state ∧
      reg t 1 = a.b.now ∧
      reg t 2 = frameBase a.b + 72 := by
  let t := op910123e2 s
  have run := site25 e (c.atPC pc)
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.now,c.request⟩,rfl,?_,state,now,congrArg (· + 72) c.sp⟩
  · exact run
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

def peerLog (b : Buffers) := chooseLog b ++ if b.app then shiftLog b else []

theorem peer (e : Loaded load a) (c : Control a (marked a.b (original a)) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 76) :
    ∃ t, Runs a (peerLog (buffers a)) s t ∧ Control a (marked a.b (original a)) t ∧
      (bytes t.mem) = (bytes s.mem) ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 104 ∧
      reg t 0 = a.b.state ∧
      reg t 1 = a.b.now ∧
      reg t 2 = a.b.peer os.profile := by
  obtain ⟨u,run,held,same,dest,state,now,ptr⟩ := choose e c pc
  have out : a.b.output os.profile = frameBase a.b + 64 := by
    unfold Buffers.output
    rw [← frame_eq a.b os]
    cases os <;> rfl
  cases app : a.b.app with
  | false =>
    have eq : a.b.peer os.profile = frameBase a.b + 64 := by
      unfold Buffers.peer
      simp [app,out]
    simp only [app] at dest
    refine ⟨u,?_,held,congrArg bytes same,dest,state,now,?_⟩
    · simpa [peerLog,buffers,app] using run
    · rw [eq];exact ptr
  | true =>
    have eq : a.b.peer os.profile = frameBase a.b + 72 := by
      unfold Buffers.peer
      simp [app,out,BitVec.add_assoc]
    simp only [app] at dest
    obtain ⟨v,step,held',same',done,x,y,z⟩ := shift e held dest state now
    refine ⟨v,?_,held',congrArg bytes (same'.trans same),done,x,y,?_⟩
    · simpa [peerLog,buffers,app] using run.append step
    · rw [eq];exact z

end Quic.FrameClose.ARM64
