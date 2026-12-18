import Proofs.QuicOnStreamFrameX86Resumed
import Proofs.QuicOnStreamFrameSlot
import Proofs.QuicHeapFreeX86Control
import Proofs.QuicRxLimitsX86_64Flags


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

def checkLog (p : Buffers) : List Event :=
  [⟨p.entry + 63, 4, [(.read, p.output+8, 8)]⟩,
   ⟨p.entry + 67, 3, []⟩,
   ⟨p.entry + 70, 6, []⟩]

structure Tested (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off
  status : s.regs.rax = 0
  state : s.regs.r15 = a.b.state
  output : s.regs.r14 = a.b.output
  inputAddr : s.regs.r12 = a.b.request
  payload : s.regs.r13 = a.b.data
  stop : s.regs.rbx = Registered.stop a.input
  slot : s.regs.rbp = selected a.input

def destination (a : Invocation os) := if (resolved a.input).offset = 0 then 221 else 76

theorem exit_pc (e : Loaded load a) : canonical (a.b.entry + 221) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,
    by simp [Buffers.images],e.geometry.site (d := 221) (by change 221 < (fetchImage os.profile).length; cases os <;> decide)⟩).2

theorem test (e : Loaded load a) (r : Resumed a s) (h : Resolved a s) :
    ∃ t, Runs a (checkLog (buffers a)) s t ∧ Tested a t (destination a) ∧ bytes t.mem = bytes s.mem := by
  have g := e.geometry
  have fit : (a.b.output+8).toNat + 8 ≤ 2^64 := subvalid g.answer g.answerWords.2.1
  have zero : selected a.input = 0#64 ↔ (resolved a.input).offset = 0 := selected_zero a.input g
  have val : wordAt (bytes s.mem) (a.b.output+8) = selected a.input := h.offset
  have c := r.base
  have p := c.atPC r.pc
  let u := op498b6e08 s
  have atU : At a u 67 := ⟨by change s.rip+4 = _; rw [p.pc,BitVec.add_assoc]; rfl,c.live,c.frame⟩
  have slot : u.regs.rbp = selected a.input := by
    change s.mem.readSize .q (s.regs.r14 + 8) = _
    rw [r.output,read_word _ _ fit,val]
  let v := op4885ed u
  have atV : At a v 70 := ⟨by change u.rip+3 = _; rw [atU.pc,BitVec.add_assoc]; rfl,c.live,c.frame⟩
  have bit : Cc.e.eval v.flags = decide (selected a.input = 0) := by
    rw [← slot]; exact Quic.HeapFree.X86_64.flag_zero u u.regs.rbp
  let t := {v with rip := (buffers a).entry + BitVec.ofNat 64 (destination a)}
  have eq : op0f8491000000 v = t := by
    unfold op0f8491000000 t destination
    rw [bit,atV.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 70 + 6 + 145 = a.b.entry+221 := by
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [decide_eq_true_eq,selected_zero a.input g,dst,Cpu.setRipChecked,exit_pc e,if_true]
    split <;> first | rfl | rw [BitVec.add_assoc]; rfl
  have run := ((site19 e p).append (site20 e atU)).append (site21 e atV)
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.ambient,c.sp⟩,
    rfl,r.status,r.state,r.output,r.inputAddr,r.payload,r.stop,slot⟩,rfl⟩
  simp only [observe,List.cons_append,List.nil_append,p.pc,show (op498b6e08 s).rip = _ from atU.pc,
    show (op4885ed (op498b6e08 s)).rip = _ from atV.pc,Ea.addr,Ea.offset,
    Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
    Bool.false_eq_true,if_false,r.output] at run
  exact run

end Quic.OnStreamFrame.X86_64
