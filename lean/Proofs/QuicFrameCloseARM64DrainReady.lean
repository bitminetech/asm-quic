import Proofs.QuicFrameCloseARM64Peer
import Proofs.QuicFrameClosePeerSlot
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


structure DrainReady (a : Invocation os) (s : State) : Prop where
  held : Held a (marked a.b (original a)) s
  pc : s.pc = a.b.drain
  link : reg s 30 = a.b.entry + 108
  conn : reg s 0 = a.b.state
  time : reg s 1 = a.b.now
  errorPtr : reg s 2 = a.b.peer os.profile

def drainLog (p : Buffers) : List Event :=
  [⟨p.entry + 104, 4, []⟩]

theorem enter_drain (e : Loaded load a) (c : Control a (marked a.b (original a)) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 104)
    (state : reg s 0 = a.b.state) (handle : reg s 1 = a.b.now)
    (output : reg s 2 = a.b.peer os.profile) :
    ∃ t, Runs a (drainLog a.b) s t ∧ DrainReady a t ∧
      wordAt (bytes t.mem) (a.b.peer os.profile) = wordAt (bytes s.mem) (a.b.peer os.profile) := by
  let t := op97ffeb72 s
  refine ⟨t,site26 e (c.atPC pc),
    ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
      c.sp,c.state,c.now,c.request⟩,?_,?_,state,handle,output⟩,rfl⟩
  · change s.pc + (-21048) = _
    rw [pc]
    exact drain_target e
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl

def acceptLog (b : Buffers) := markLog b ++ peerLog b ++ drainLog b

theorem to_drain (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 68) :
    ∃ t, Runs a (acceptLog a.b) s t ∧ DrainReady a t ∧
      wordAt (bytes t.mem) (a.b.peer os.profile) = wordAt (bytes s.mem) (a.b.peer os.profile) := by
  obtain ⟨u,w,held,next,stack⟩ := mark e c pc
  obtain ⟨v,r,control,same,dest,conn,clock,ptr⟩ := peer e held next
  obtain ⟨t,call,ready,preserve⟩ := enter_drain e control dest conn clock ptr
  refine ⟨t,(w.append r).append call,ready,?_⟩
  rw [preserve,same]
  exact stack _ (peerCell e.geometry).read

end Quic.FrameClose.ARM64
