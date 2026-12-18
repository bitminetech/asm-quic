import Proofs.QuicPeerStreamX86Call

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

structure Looking (a : Invocation os) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) (original a)
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  sp : s.regs.rsp = a.b.childSP os.profile
  state : s.regs.r15 = a.b.state
  output : s.regs.r13 = a.b.output
  conn : s.regs.rbx = a.b.state + BitVec.ofNat 64 a.input.layout.base.conn
  owner : wordAt (bytes s.mem) ((buffers a).localBase os.profile) = BitVec.ofNat 64 a.input.layout.base.conn
  pc : s.rip = a.b.lookup
  link : s.mem.readSize .q s.regs.rsp = a.b.lookupRet os.profile
  arg : s.regs.rdi = a.b.state
  head : s.regs.rsi = streamHead a.b a.input.layout
  query : s.regs.rdx = a.b.request + 8
  dest : s.regs.rcx = a.b.lookupOut os.profile
  id : s.regs.rbp = BitVec.ofNat 64 a.input.id.val

theorem child_stack (a : Invocation os) :
    frameBase (buffers a) - 8 = a.b.childSP os.profile := by
  unfold buffers
  rw [frame_eq _ os,Buffers.childSP]
  cases os <;> rfl

theorem lookup_link (e : Loaded load a) :
    a.b.lookupRet os.profile = a.calls.lookup.actualCall + 5 := by
  rw [lookupCall e.located e.link e.incoming.1,lookupResume]
  cases os <;> rfl

theorem lookup_offset (a : Invocation os) :
    a.b.lookupRet os.profile = a.b.entry + BitVec.ofNat 64 63 := by
  cases os <;> rfl

def issueLog (p : Buffers) : List Event :=
  [⟨p.entry + 58, 5, [(.write,frameBase p - 8,8)]⟩]

theorem issue (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 58) (arg : s.regs.rdi = a.b.state)
    (head : s.regs.rsi = streamHead a.b a.input.layout)
    (query : s.regs.rdx = a.b.request + 8)
    (dest : s.regs.rcx = a.b.lookupOut os.profile)
    (id : s.regs.rbp = BitVec.ofNat 64 a.input.id.val) :
    ∃ t, Runs a (issueLog (buffers a)) s t ∧ Looking a t := by
  have p := c.atPC (off := 58) pc
  let t := ope8b1f7ffff s
  have run := site19 e p (by rw [pc,lookup_target e]; exact lookup_canonical e)
  have target : t.rip = a.b.lookup := by
    unfold t ope8b1f7ffff; dsimp only
    rw [pc]; exact lookup_target e
  have resume : s.rip + 5 = a.b.lookupRet os.profile := by
    rw [pc,lookup_offset a,BitVec.add_assoc]; rfl
  obtain ⟨frame,view,spill,ret,mem⟩ := nested_return e c (t := t)
    (a.b.lookupRet os.profile) (by rw [← resume]; rfl)
  refine ⟨t,?_,frame,view,spill,c.live,c.ambient,?_,c.state,c.output,c.conn,?_,
    target,?_,arg,head,query,dest,id⟩
  · simp only [observe,pc,c.sp] at run
    exact run
  · change s.regs.rsp-8 = _
    rw [c.sp,child_stack a]
  · rw [mem]; exact nested_owner e c _
  · change t.mem.readSize .q (s.regs.rsp-8) = _
    rw [c.sp]; exact ret

end Quic.PeerStream.X86_64
