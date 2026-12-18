import Proofs.QuicOnMaxStreamDataX86Call

namespace Quic.OnMaxStreamData.X86_64

open X86
open Quic.Baseline Quic.OnMaxStreamData.Registered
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
  r13 : s.regs.r13 = a.initial.regs.r13
  r14 : s.regs.r14 = a.initial.regs.r14
  r15 : s.regs.r15 = a.initial.regs.r15
  sp : s.regs.rsp = a.b.childSP os.profile
  state : s.regs.rbx = a.b.state
  output : s.regs.rbp = a.b.output
  maximum : s.regs.r12 = BitVec.ofNat 64 a.input.maximum.val
  pc : s.rip = a.b.peer.entry
  link : s.mem.readSize .q s.regs.rsp = a.b.peer.ret
  arg : s.regs.rdi = a.b.state
  req : s.regs.rsi = a.b.request
  dest : s.regs.rdx = a.b.output

def issueLog (p : Buffers) : List Event :=
  [⟨p.entry + 4, 3, []⟩,
   ⟨p.entry + 7, 3, []⟩,
   ⟨p.entry + 10, 4, [(.read,p.request + 16,8)]⟩,
   ⟨p.entry + 14, 5, [(.write,frameBase p - 8,8)]⟩]

theorem issue (e : Loaded load a) (c : Pushed a s 0 4) :
    ∃ t, Runs a (issueLog (buffers a)) s t ∧ Looking a t := by
  obtain ⟨view,spill⟩ := c.saving.done
  have fit := subvalid e.geometry.event e.geometry.maximum.1
  have arg : s.regs.rdi = a.b.state := (congrArg (·.rdi) c.regs).trans e.state
  have req : s.regs.rsi = a.b.request := (congrArg (·.rsi) c.regs).trans e.request
  have dest : s.regs.rdx = a.b.output := (congrArg (·.rdx) c.regs).trans e.output
  have sp : s.regs.rsp = frameBase (buffers a) := c.sp
  have val : s.mem.readSize .q (s.regs.rsi+16) = BitVec.ofNat 64 a.input.maximum.val := by
    rw [req,read_word _ _ fit,view.maximum e.geometry a.input]
  have p3 := c.atPC
  let s4 := op4889fb s
  have r3 := site3 e p3
  have p4 : At a s4 7 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.rip + 3 = _
    rw [p3.pc,BitVec.add_assoc]
    rfl
  let s5 := op4889d5 s4
  have r4 := site4 e p4
  have p5 : At a s5 10 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s4.rip + 3 = _
    rw [p4.pc,BitVec.add_assoc]
    rfl
  let s6 := op4c8b6610 s5
  have r5 := site5 e p5
  have p6 : At a s6 14 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s5.rip + 4 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  let t := ope87dfaffff s6
  have r6 := site6 e p6 (by rw [p6.pc,peer_target e]; exact peer_canonical e)
  have target : t.rip = a.b.peer.entry := by
    unfold t ope87dfaffff; dsimp only
    rw [p6.pc]; exact peer_target e
  have resume : s6.rip + 5 = a.b.peer.ret := by
    rw [p6.pc,e.located.resume,BitVec.add_assoc]
    cases os <;> rfl
  have run := (((r3.append r4).append r5).append r6)
  have ctl : Control a (original a) s6 := ⟨sp,c.atPC.frame,view,spill⟩
  obtain ⟨frame,view',spill',link,_⟩ := nested_return e ctl (t := t) a.b.peer.ret
    (by rw [← resume]; rfl)
  refine ⟨t,?_,frame,view',spill',c.atPC.live,c.ambient,
    congrArg (fun x => x.r13) c.regs,
    congrArg (fun x => x.r14) c.regs,
    congrArg (fun x => x.r15) c.regs,
    congrArg (· - 8) sp |>.trans (child_stack a),arg,dest,val,target,?_,arg,req,dest⟩
  · have req' : s5.regs.rsi = (buffers a).request := req
    have sp' : s6.regs.rsp = frameBase (buffers a) := sp
    simp only [observe,List.cons_append,List.nil_append,p3.pc,p4.pc,p5.pc,p6.pc,
      Ea.addr,Ea.offset,Regs.get,req',sp',show (buffers a).request + 0 = (buffers a).request by bv_omega,Bool.false_eq_true,if_false] at run
    exact run
  · change t.mem.readSize .q (s.regs.rsp-8) = _
    rw [sp]; exact link

end Quic.OnMaxStreamData.X86_64
