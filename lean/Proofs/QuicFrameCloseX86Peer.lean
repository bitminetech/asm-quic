import Proofs.QuicFrameCloseX86Choose

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


def shiftLog (p : Buffers) : List Event :=
  [⟨p.entry + 74, 5, []⟩]

theorem shift (e : Loaded load a) (c : Control a (marked a.b (original a)) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 74)
    (state : s.regs.rdi = a.b.state)
    (now : s.regs.rsi = a.b.now) :
    ∃ t, Runs a (shiftLog (buffers a)) s t ∧ Control a (marked a.b (original a)) t ∧
      t.mem = s.mem ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 79 ∧
      t.regs.rdi = a.b.state ∧
      t.regs.rsi = a.b.now ∧
      t.regs.rdx = frameBase a.b + 8 := by
  let t := op488d542408 s
  have run := site22 e (c.atPC pc)
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.now,c.request⟩,rfl,?_,state,now,congrArg (· + 8) c.sp⟩
  · simp only [observe,pc] at run; exact run
  · change s.rip + 5 = _
    rw [pc,BitVec.add_assoc]
    rfl

def peerLog (b : Buffers) := chooseLog b ++ if b.app then shiftLog b else []

theorem peer (e : Loaded load a) (c : Control a (marked a.b (original a)) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 57) :
    ∃ t, Runs a (peerLog (buffers a)) s t ∧ Control a (marked a.b (original a)) t ∧
      (bytes t.mem) = (bytes s.mem) ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 79 ∧
      t.regs.rdi = a.b.state ∧
      t.regs.rsi = a.b.now ∧
      t.regs.rdx = a.b.peer os.profile := by
  obtain ⟨u,run,held,same,dest,state,now,ptr⟩ := choose e c pc
  have out : a.b.output os.profile = frameBase a.b := by
    unfold Buffers.output
    rw [← frame_eq a.b os]
    cases os <;> simp <;> rfl
  cases app : a.b.app with
  | false =>
    have eq : a.b.peer os.profile = frameBase a.b := by
      unfold Buffers.peer
      simp [app,out]
    simp only [app] at dest
    refine ⟨u,?_,held,congrArg bytes same,dest,state,now,?_⟩
    · simpa [peerLog,buffers,app] using run
    · rw [eq];exact ptr
  | true =>
    have eq : a.b.peer os.profile = frameBase a.b + 8 := by
      unfold Buffers.peer
      simp [app,out]
    simp only [app] at dest
    obtain ⟨v,step,held',same',done,x,y,z⟩ := shift e held dest state now
    refine ⟨v,?_,held',congrArg bytes (same'.trans same),done,x,y,?_⟩
    · simpa [peerLog,buffers,app] using run.append step
    · rw [eq];exact z

end Quic.FrameClose.X86_64
