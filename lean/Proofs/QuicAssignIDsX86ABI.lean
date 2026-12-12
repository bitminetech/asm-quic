import Proofs.QuicAssignIDsX86Safety

namespace Quic.AssignIDs.X86_64
open X86 Baseline
open Quic.StreamCredit.X86_64 (allOnes)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private def ambient (s : Cpu) : Cpu :=
  {s with regs := default, rip := 0, flags := default, mem := default, oracle := default, ms := none}

private def Frame (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → r ≠ .rdi →
    r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .rsp → t.regs.get r = s.regs.get r) ∧
  t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s

private theorem Frame.trans {s t u : Cpu} (st : Frame s t) (tu : Frame t u) : Frame s u :=
  ⟨fun r a b c d e f g h i => (tu.1 r a b c d e f g h i).trans (st.1 r a b c d e f g h i),
    tu.2.1.trans st.2.1, tu.2.2.1.trans st.2.2.1, tu.2.2.2.trans st.2.2.2⟩

private theorem Frame.preserved {s t : Cpu} (f : Frame s t) (liveS : s.ms = none) (liveT : t.ms = none) :
    preserved s t := by
  refine ⟨f.1, f.2.1, f.2.2.1, ?_⟩
  have h := congrArg (fun c : Cpu =>
    { c with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle }) f.2.2.2
  cases s
  simp_all [ambient]

private theorem stepFrame (s : Cpu) (i : Fin offsets.length) (live : s.ms = none) :
    Frame s (step (encodings[i.val]'(by exact i.isLt)).2 s) := by
  obtain ⟨i, hi⟩ := i
  change i < 27 at hi
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [encodings, List.getElem_cons_zero, List.getElem_cons_succ, step, Cpu.stopped, live,
      Option.isSome_none, Bool.false_eq_true, if_false, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, imulrEncodable, show (Size.q != Size.b) = true by decide, if_true]
  all_goals
    simp [Frame, ambient, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Oracle.draw,
      Cpu.writeOperand, Cpu.writeMem, Cpu.setRipChecked, Cpu.halt, Flags.add, Flags.sub, Flags.inc,
      Flags.mulFlags, Flags.logic, Flags.fromResult, Value.writeView, Regs.set, Regs.get]
  all_goals
    repeat' split
    all_goals simp_all [Frame, ambient, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Oracle.draw, Cpu.writeOperand, Cpu.writeMem, Cpu.setRipChecked, Cpu.halt, Flags.add,
      Flags.sub, Flags.inc, Flags.mulFlags, Flags.logic, Flags.fromResult, Value.writeView,
      Regs.set, Regs.get]
  all_goals
    intro register
    cases register <;> simp_all [Regs.get]

theorem Walk.preserved {base stop : Address} {s t : Cpu} {es : List Access}
    (walk : Walk base stop es s t) (liveS : s.ms = none) (liveT : t.ms = none) : preserved s t := by
  apply Frame.preserved _ liveS liveT
  clear liveS liveT
  induction walk with
  | nil => exact ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩
  | @cons s t u i es pc loaded live notReturn effect tail ih =>
    have framed := stepFrame s i live
    rw [effect] at framed
    exact framed.trans ih

end Quic.AssignIDs.X86_64
