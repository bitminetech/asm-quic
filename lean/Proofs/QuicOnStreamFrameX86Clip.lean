import Proofs.QuicOnStreamFrameClip
import Proofs.QuicSegmentAddX86Compare
import Proofs.QuicOnStreamFrameX86Decision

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

structure Clipped (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off
  state : s.regs.r15 = a.b.state
  output : s.regs.r14 = a.b.output
  inputAddr : s.regs.r12 = a.b.request
  payload : s.regs.r13 = a.b.data
  stop : s.regs.rbx = Registered.stop a.input
  current : s.regs.rax = cursor a.input
  offset : s.regs.rdx = first a.input

def afterClip (a : Invocation os) :=
  if a.input.size.stop ≤ Registered.start a.input then 221 else 161

def clipLog (p : Buffers) (loc : Address) (_moved : Bool) : List Event :=
  [⟨p.entry + 137, 7, [(.read, loc, 8)]⟩,
   ⟨p.entry + 144, 5, [(.read, p.request + 16, 8)]⟩,
   ⟨p.entry + 149, 3, []⟩,
   ⟨p.entry + 152, 4, []⟩,
   ⟨p.entry + 156, 3, []⟩,
   ⟨p.entry + 159, 2, []⟩]

theorem clip (e : Loaded load a) (k : Assessed a s 137)
    (nz : (resolved a.input).offset ≠ 0) (small : a.input.size.stop < StreamRead.streamLimit)
    (ok : creditError a.input = 0#64) (h : CheckedLimits a.input (bytes s.mem)) :
    ∃ t, Runs a (clipLog a.b (location a.input 312) (decide (a.input.size.offset < Registered.start a.input))) s t ∧
      Clipped a t (afterClip a) ∧ bytes t.mem = bytes s.mem := by
  have c := k.base
  have f := field a.input e.geometry nz 312 (by decide) (by decide)
  have read := doneRead a.input f h ok
  have p := c.atPC k.pc
  let u37 := op488b8538010000 s
  have r36 := site36 e p
  have p37 : At a u37 144 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u38 := op498b542410 u37
  have r37 := site37 e p37
  have p38 : At a u38 149 := by
    refine ⟨?_,p37.live,p37.frame⟩
    change u37.rip + 5 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  let u39 := op4839d0 u38
  have r38 := site38 e p38
  have p39 : At a u39 152 := by
    refine ⟨?_,p38.live,p38.frame⟩
    change u38.rip + 3 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  let u40 := op480f42c2 u39
  have r39 := site39 e p39
  have p40 : At a u40 156 := by
    refine ⟨?_,p39.live,p39.frame⟩
    change u39.rip + 4 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  let u41 := op4839d8 u40
  have r40 := site40 e p40
  have p41 : At a u41 159 := by
    refine ⟨?_,p40.live,p40.frame⟩
    change u40.rip + 3 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  have run := r36.append (r37.append (r38.append (r39.append (r40))))

  have done : u37.regs.rax = doneWord a.input := by
    change s.mem.readSize .q (s.regs.rbp + 312) = _
    rw [k.ptr,show pointer a.input + 312 = location a.input 312 by rfl,read_word _ _ f.fit,read]
  have off : u38.regs.rdx = first a.input := by
    have req := requestCell e.geometry 16 (by decide) (by decide)
    have val := (Framed.requestSame e c.frame).read e.geometry 16 (by decide)
    change s.mem.readSize .q (s.regs.r12 + 16#64) = _
    rw [k.inputAddr,read_word _ _ req.fit,val]
    exact congrArg (BitVec.ofNat 64) a.input.offset
  have cond : Cc.b.eval u39.flags = decide (delivered a.input < a.input.size.offset) := by
    change Cc.b.eval (Flags.sub .q u37.regs.rax u38.regs.rdx u38.flags) = _
    rw [off,done,Quic.SegmentAdd.X86_64.unsignedLT,firstNat,doneNat]
  have cur : u41.regs.rax = cursor a.input := by
    change (if Cc.b.eval u39.flags then u38.regs.rdx else u37.regs.rax) = _
    rw [cond,done,off]
    by_cases b : delivered a.input < a.input.size.offset
    · rw [if_pos (decide_eq_true b),cursorOfLE _ (by omega)]
    · rw [if_neg (by simp [b]),cursorOfGE _ (by omega)]
  have ge : Cc.ae.eval u41.flags = decide (a.input.size.stop ≤ Registered.start a.input) := by
    change Cc.ae.eval (Flags.sub .q u41.regs.rax s.regs.rbx u40.flags) = _
    rw [cur,k.stop,Quic.SegmentAdd.X86_64.unsignedGE,cursorNat,endNat _ small]
  let t := {u41 with rip := (buffers a).entry + BitVec.ofNat 64 (afterClip a)}
  have eq : op733c u41 = t := by
    unfold op733c t afterClip
    rw [ge,p41.pc]

    have dst : (buffers a).entry + BitVec.ofNat 64 159 + 2 + 60 = a.b.entry+221 := by
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,exit_pc e,if_true]
    by_cases hit : a.input.size.stop ≤ Registered.start a.input <;> simp [hit,BitVec.add_assoc]
  have path := run.append (site41 e p41)
  rw [eq] at path
  refine ⟨t,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.ambient,c.sp⟩,
    rfl,k.state,k.output,k.inputAddr,k.payload,k.stop,cur,off⟩,rfl⟩

  have last : (op4839d8 u40).rip = (buffers a).entry + BitVec.ofNat 64 159 := p41.pc
  have src : u37.regs.r12 = a.b.request := k.inputAddr
  simp only [observe,List.cons_append,List.nil_append,p.pc,p37.pc,p38.pc,p39.pc,p40.pc,last,
    Ea.addr,Ea.offset,Regs.get,k.ptr,src,show ∀ x : Address, x + 0 = x from fun x => BitVec.add_zero x,
    Bool.false_eq_true,if_false] at path
  exact path

end Quic.OnStreamFrame.X86_64
