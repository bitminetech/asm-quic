import Proofs.QuicFrameCloseX86Peer
import Proofs.QuicFrameClosePeerSlot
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


structure DrainReady (a : Invocation os) (s : Cpu) : Prop where
  held : Held a (marked a.b (original a)) s
  pc : s.rip = a.b.drain
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 84
  conn : s.regs.rdi = a.b.state
  time : s.regs.rsi = a.b.now
  errorPtr : s.regs.rdx = a.b.peer os.profile
  sp : s.regs.rsp = frameBase a.b - 8

def drainLog (p : Buffers) : List Event :=
  [⟨p.entry + 79, 5, [(.write,frameBase p - 8,8)]⟩]

theorem enter_drain (e : Loaded load a) (c : Control a (marked a.b (original a)) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 79)
    (state : s.regs.rdi = a.b.state) (handle : s.regs.rsi = a.b.now)
    (output : s.regs.rdx = a.b.peer os.profile) :
    ∃ t, Runs a (drainLog a.b) s t ∧ DrainReady a t ∧
      wordAt (bytes t.mem) (a.b.peer os.profile) = wordAt (bytes s.mem) (a.b.peer os.profile) := by
  let t := ope8ecacffff s
  have target : s.rip + 5 + (-21268) = a.b.drain := by rw [pc]; exact drain_target e
  have run := site23 e (c.atPC pc) (by rw [target]; exact drain_canonical e)
  obtain ⟨frame,view,spill,link,store⟩ := nested_return e c (s.rip+5) (t := t) rfl
  refine ⟨t,?_,⟨⟨frame,view,spill,c.live,c.ambient,c.reserved,c.state,c.now,c.request⟩,
    target,?_,state,handle,output,congrArg (· - 8) c.sp⟩,?_⟩
  · simp only [observe,pc,c.sp] at run
    exact run
  · rw [link,pc,BitVec.add_assoc]
    rfl


  · rw [store]
    apply wordPreserved
    left
    rw [(nested_cell e).2,frame_eq _ os]
    exact peerFloor e.geometry

def acceptLog (b : Buffers) := markLog b ++ peerLog b ++ drainLog b

theorem to_drain (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 49) :
    ∃ t, Runs a (acceptLog a.b) s t ∧ DrainReady a t ∧
      wordAt (bytes t.mem) (a.b.peer os.profile) = wordAt (bytes s.mem) (a.b.peer os.profile) := by
  obtain ⟨u,w,held,next,stack⟩ := mark e c pc
  obtain ⟨v,r,control,same,dest,conn,clock,ptr⟩ := peer e held next
  obtain ⟨t,call,ready,preserve⟩ := enter_drain e control dest conn clock ptr
  refine ⟨t,(w.append r).append call,ready,?_⟩
  rw [preserve,same]
  exact stack _ (peerCell e.geometry).read

end Quic.FrameClose.X86_64
