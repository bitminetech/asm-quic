import Proofs.QuicPeerStreamARM64Gate

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem head_address (a : Invocation os) :
    a.b.state + BitVec.ofNat 64 a.input.layout.base.conn + 2184 = streamHead a.b a.input.layout := by
  unfold streamHead StreamFree.Layout.root
  rw [BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem result_address (a : Invocation os) :
    frameBase (buffers a) + 104 = a.b.lookupOut os.profile := by
  unfold Buffers.lookupOut
  rw [← local_address a,BitVec.add_assoc]
  rfl

def argsLog (p : Buffers) : List Event :=
  [⟨p.entry + 56, 4, []⟩,
   ⟨p.entry + 60, 4, []⟩,
   ⟨p.entry + 64, 4, []⟩]

theorem args (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 56)
    (state : reg s 0 = a.b.state) (req : reg s 1 = a.b.request)
    (id : reg s 20 = BitVec.ofNat 64 a.input.id.val) :
    ∃ t, Runs a (argsLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 68 ∧
      reg t 0 = a.b.state ∧ reg t 1 = streamHead a.b a.input.layout ∧
      reg t 2 = a.b.request + 8 ∧ reg t 3 = a.b.lookupOut os.profile ∧
      reg t 20 = BitVec.ofNat 64 a.input.id.val := by
  have p14 := c.atPC (off := 56) pc
  let u15 := op91002022 s
  have r14 := site14 e p14
  have p15 : At a u15 60 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  let u16 := op91222261 u15
  have r15 := site15 e p15
  have p16 : At a u16 64 := by
    refine ⟨?_,c.live,c.frame⟩
    change u15.pc + 4 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  let u17 := op9101a3e3 u16
  have r16 := site16 e p16
  have p17 : At a u17 68 := by
    refine ⟨?_,c.live,c.frame⟩
    change u16.pc + 4 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl
  refine ⟨u17,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,p17.pc,state,?_,congrArg (· + 8) req,?_,id⟩
  · have run := ((r14.append r15).append r16)
    simp only [observe,List.cons_append,List.nil_append] at run
    exact run
  · exact Eq.trans (congrArg (· + 2184) c.conn) (head_address a)
  · exact Eq.trans (congrArg (· + 104) c.sp) (result_address a)

end Quic.PeerStream.ARM64
