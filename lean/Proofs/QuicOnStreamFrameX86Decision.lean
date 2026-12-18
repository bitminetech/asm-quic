import Proofs.QuicOnStreamFrameX86Assessed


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

def decisionLog (p : Buffers) : List Event :=
  [⟨p.entry + 131, 4, [(.read,p.output,8)]⟩,
   ⟨p.entry + 135, 2, []⟩]

def afterCredit (a : Invocation os) : Nat :=
  if creditError a.input = 0#64 then 137 else 221

theorem decision (e : Loaded load a) (k : Assessed a s 131)
    (h : CheckedLimits a.input (bytes s.mem)) :
    ∃ t, Runs a (decisionLog (buffers a)) s t ∧ Assessed a t (afterCredit a) ∧
      bytes t.mem = bytes s.mem := by
  have g := e.geometry
  have c := k.base
  have fit := subvalid g.answer g.answerWords.1
  have val := h.code
  have p := c.atPC k.pc
  let u := op49833e00 s
  have atU : At a u 135 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have code : s.mem.readSize .q s.regs.r14 = creditError a.input := by
    rw [k.output,read_word _ _ fit,val]
  have bit : Cc.ne.eval u.flags = !(creditError a.input == 0#64) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q s.regs.r14) 0 s.flags) = _
    rw [code]
    unfold creditError
    cases (creditResult a.input).decision <;> rfl
  let t := {u with rip := (buffers a).entry + BitVec.ofNat 64 (afterCredit a)}
  have eq : op7554 u = t := by
    unfold op7554 t afterCredit
    rw [bit,atU.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 135 + 2 + 84 = a.b.entry + 221 := by
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,exit_pc e,if_true]
    by_cases z : creditError a.input = 0#64 <;> simp [z,BitVec.add_assoc]
  have run := (site34 e p).append (site35 e atU)
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.ambient,c.sp⟩,
    rfl,k.status,k.state,k.output,k.inputAddr,k.payload,k.stop,k.ptr⟩,rfl⟩
  change Runs a ([observe s _] ++ [observe u _]) s t at run
  simp only [observe,List.cons_append,List.nil_append,p.pc,atU.pc,Ea.addr,Ea.offset,Regs.get,
    Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
    Bool.false_eq_true,if_false,k.output] at run
  exact run

end Quic.OnStreamFrame.X86_64
