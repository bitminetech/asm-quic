import Proofs.QuicPeerStreamX86StageArgs

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {k : Nat}

structure Creating (a : Invocation os) (m : Bytes) (k : Nat) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  sp : s.regs.rsp = a.b.childSP os.profile
  state : s.regs.r15 = a.b.state
  output : s.regs.r13 = a.b.output
  conn : s.regs.rbx = a.b.state + BitVec.ofNat 64 a.input.layout.base.conn
  owner : wordAt (bytes s.mem) ((buffers a).localBase os.profile) = BitVec.ofNat 64 a.input.layout.base.conn
  pc : s.rip = a.b.create
  link : s.mem.readSize .q s.regs.rsp = a.b.createRet os.profile
  arg : s.regs.rdi = a.b.state
  request : s.regs.rsi = a.b.localBase os.profile
  bit : s.regs.rbp = BitVec.ofNat 64 (initiator a.input)
  limit : s.regs.r12 = BitVec.ofNat 64 (ordinal a.input)
  current : s.regs.r14 = BitVec.ofNat 64 k
  prepared : Prepared os.profile a.input k (bytes s.mem)

theorem create_link (e : Loaded load a) :
    a.b.createRet os.profile = a.calls.create.actualCall + 5 := by
  rw [createCall e.located e.link e.incoming.1,createResume]
  cases os <;> rfl

theorem create_offset (a : Invocation os) :
    a.b.createRet os.profile = a.b.entry + BitVec.ofNat 64 170 := by
  cases os <;> rfl

theorem nested_prepared (e : Loaded load a) (c : Staged a m k s) (link : Address) :
    Prepared os.profile a.input k
      (Quic.StreamFree.Registered.written (bytes s.mem) (frameBase (buffers a)-8) link) := by
  have h := (nested_cell e).2
  have eq : a.b.localBase os.profile = frameBase (buffers a) := by
    rw [← local_address a]; bv_omega
  refine ⟨nested_owner e c.toControl _,?_,?_⟩
  · rw [wordPreserved]
    · exact c.prepared.stream
    · rw [(lookupWord e.geometry).2.1,eq]; omega
  · rw [wordPreserved]
    · exact c.prepared.pending
    · rw [tagNat e,eq]; omega

def invokeLog (p : Buffers) : List Event :=
  [⟨p.entry + 159, 3, []⟩,
   ⟨p.entry + 162, 3, []⟩,
   ⟨p.entry + 165, 5, [(.write,frameBase p - 8,8)]⟩]

theorem invoke (e : Loaded load a) (c : Staged a m k s) :
    ∃ t, Runs a (invokeLog (buffers a)) s t ∧ Creating a m k t := by
  have p43 := c.atPC (off := 159) c.pc
  let u44 := op4c89ff s
  have r43 := site43 e p43
  have p44 : At a u44 162 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  let u45 := op4889e6 u44
  have r44 := site44 e p44
  have p45 : At a u45 165 := by
    refine ⟨?_,c.live,c.frame⟩
    change u44.rip + 3 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  have sp : u45.regs.rsp = frameBase (buffers a) := c.sp
  let t := ope806f5ffff u45
  have r45 := site45 e p45 (by rw [p45.pc,create_target e]; exact create_canonical e)
  have target : t.rip = a.b.create := by
    unfold t ope806f5ffff; dsimp only
    rw [p45.pc]; exact create_target e
  have resume : u45.rip + 5 = a.b.createRet os.profile := by
    rw [p45.pc,create_offset a,BitVec.add_assoc]; rfl
  have request : u45.regs.rsi = a.b.localBase os.profile := by
    change s.regs.rsp = _
    rw [c.sp,← local_address a]; bv_omega
  have steps := (r43.append r44).append r45
  obtain ⟨frame,view,spill,ret,mem⟩ := nested_return e c.toControl (t := t)
    (a.b.createRet os.profile) (by rw [← resume]; rfl)
  refine ⟨t,?_,frame,view,spill,c.live,c.ambient,?_,c.state,c.output,c.conn,?_,
    target,?_,c.state,request,c.bit,c.limit,c.current,?_⟩
  · simp only [observe,p43.pc,p44.pc,p45.pc,sp,List.cons_append,List.nil_append] at steps
    exact steps
  · change u45.regs.rsp-8 = _
    rw [sp,child_stack a]
  · rw [mem]; exact nested_owner e c.toControl _
  · change t.mem.readSize .q (u45.regs.rsp-8) = _
    rw [sp]; exact ret
  · rw [mem]; exact nested_prepared e c _

end Quic.PeerStream.X86_64
