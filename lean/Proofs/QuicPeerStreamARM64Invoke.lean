import Proofs.QuicPeerStreamARM64StageArgs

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

variable {m : Bytes} {k : Nat}

structure Creating (a : Invocation os) (m : Bytes) (k : Nat) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    reg s 31 = reg a.initial 31
  sp : s.sp = a.b.childSP os.profile
  state : reg s 24 = a.b.state
  output : reg s 23 = a.b.output
  conn : reg s 19 = a.b.state + BitVec.ofNat 64 a.input.layout.base.conn
  owner : wordAt (bytes s.mem) ((buffers a).localBase os.profile) = BitVec.ofNat 64 a.input.layout.base.conn
  pc : s.pc = a.b.create
  link : reg s 30 = a.b.createRet os.profile
  arg : reg s 0 = a.b.state
  request : reg s 1 = a.b.localBase os.profile
  bit : reg s 20 = BitVec.ofNat 64 (initiator a.input)
  limit : reg s 21 = BitVec.ofNat 64 (ordinal a.input)
  current : reg s 22 = BitVec.ofNat 64 k
  prepared : Prepared os.profile a.input k (bytes s.mem)

theorem create_link (e : Loaded load a) :
    a.b.createRet os.profile = a.calls.create.actualCall + 4 := by
  rw [createCall e.located e.link e.incoming.1,createResume]
  cases os <;> rfl

theorem create_offset (a : Invocation os) :
    a.b.createRet os.profile = a.b.entry + BitVec.ofNat 64 184 := by
  cases os <;> rfl

def invokeLog (p : Buffers) : List Event :=
  [⟨p.entry + 172, 4, []⟩,
   ⟨p.entry + 176, 4, []⟩,
   ⟨p.entry + 180, 4, []⟩]

theorem invoke (e : Loaded load a) (c : Staged a m k s) :
    ∃ t, Runs a (invokeLog (buffers a)) s t ∧ Creating a m k t := by
  have p43 := c.atPC (off := 172) c.pc
  let u44 := opaa1803e0 s
  have r43 := site43 e p43
  have p44 : At a u44 176 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  let u45 := op910183e1 u44
  have r44 := site44 e p44
  have p45 : At a u45 180 := by
    refine ⟨?_,c.live,c.frame⟩
    change u44.pc + 4 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  let t := op97fffcef u45
  have r45 := site45 e p45
  have target : t.pc = a.b.create := by
    unfold t op97fffcef; dsimp only
    rw [p45.pc]; exact create_target e
  have resume : u45.pc + 4 = a.b.createRet os.profile := by
    rw [p45.pc,create_offset a,BitVec.add_assoc]; rfl
  have request : reg u45 1 = a.b.localBase os.profile := by
    change s.sp + 96 = _
    rw [c.sp,← local_address a]
  have steps := (r43.append r44).append r45
  exact ⟨t,steps,c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,
    c.reserved,c.sp.trans (child_stack a),c.state,c.output,c.conn,c.owner,
    target,resume,c.state,request,c.bit,c.limit,c.current,c.prepared⟩

end Quic.PeerStream.ARM64
