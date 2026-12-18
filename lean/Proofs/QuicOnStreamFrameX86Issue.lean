import Proofs.QuicOnStreamFrameX86Choose

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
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
  output : s.regs.r14 = a.b.output
  inputAddr : s.regs.r12 = a.b.request
  payload : s.regs.r13 = a.b.data
  stop : s.regs.rbx = Registered.stop a.input
  pc : s.rip = a.b.peer.entry
  link : s.mem.readSize .q s.regs.rsp = a.b.peer.ret
  arg : s.regs.rdi = a.b.state
  req : s.regs.rsi = a.b.request
  dest : s.regs.rdx = a.b.output

def issueLog (p : Buffers) : List Event :=
  [⟨p.entry + 55, 3, []⟩,
   ⟨p.entry + 58, 5, [(.write, frameBase p - 8, 8)]⟩]

theorem issue (e : Loaded load a) (c : Prepared a s) (p : At a s 55) :
    ∃ t, Runs a (issueLog (buffers a)) s t ∧ Looking a t := by
  have z := c.base
  let u18 := op4c89f2 s
  have r17 := site17 e p
  have p18 : At a u18 58 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r17
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  let t := ope8f1fdffff u18
  have call := site18 e p18 (by rw [p18.pc,peer_target e]; exact peer_canonical e)
  have target : t.rip = a.b.peer.entry := by
    unfold t ope8f1fdffff; dsimp only
    rw [p18.pc]; exact peer_target e
  have resume : u18.rip + 5 = a.b.peer.ret := by
    rw [p18.pc,e.located.resume,BitVec.add_assoc]
    cases os <;> rfl
  have path := run.append call
  have ctl : Control a (original a) u18 := ⟨z.sp,z.frame,z.view,z.spill⟩
  obtain ⟨frame,view,spill,link,_⟩ := nested_return e ctl (t := t) a.b.peer.ret
    (by rw [← resume]; rfl)
  refine ⟨t,?_,frame,view,spill,z.live,z.ambient,
    (congrArg (· - 8) z.sp).trans (child_stack a),c.state,c.output,c.inputAddr,c.payload,c.stop,
    target,?_,c.arg,c.req,c.output⟩
  · have sp : u18.regs.rsp = frameBase (buffers a) := z.sp
    simp only [observe,List.cons_append,List.nil_append,p18.pc,sp] at path
    exact path
  · change t.mem.readSize .q (s.regs.rsp-8) = _
    rw [z.sp]; exact link

end Quic.OnStreamFrame.X86_64
