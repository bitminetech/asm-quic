import Expected.QuicRangeRemoveX86Trace
import Expected.QuicRangeRemoveX86Exit
import Proofs.QuicRangeRemoveX86Iteration

namespace Quic.RangeRemove.X86_64
open X86

theorem ret (s : Cpu) (live : s.ms = none) (pc : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, pc, Value.writeView]

private theorem decrement (s : Cpu) (live : s.ms = none) :
    step ⟨.un .dec .q (.reg .rdx), 3⟩ s =
      move (flagsAt s (Flags.dec .q s.regs.rdx s.flags) (s.rip+3)) .rdx (s.regs.rdx-1) (s.rip+3) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes, Flags.subResult]

private def clear (s : Cpu) : Cpu :=
  let (af, q) := s.undefBit
  move (flagsAt q (Flags.logic .d 0 af q.flags) (q.rip+2)) .rax 0 (q.rip+2)

private theorem clearStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = clear s := by
  simp [clear, move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask]

theorem retStore (s : Cpu) (p v : Val) (apart : StackApart s p) :
    (s.mem.writeSize .q p v).readSize .q s.regs.rsp = returnAddress s := by
  unfold returnAddress Mem.readSize Mem.writeSize
  apply Mem.readN_congr
  intro i hi
  apply writeN_other
  exact apart _ hi
set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem exit_traced : ExitTraceExpected := by
  intro base s image live pc canon dest done apart stackApart
  let i := s.regs.rsi+1
  let value := s.regs.rdx-1
  let p := s.regs.rdi+72
  let m := s.mem.writeSize .q p value
  let p1 := move s .r8 i (addr base 26)
  let p2 := flagsAt p1 (Flags.sub .q i s.regs.rdx s.flags) (addr base 29)
  let p3 := {p2 with rip := addr base 61}
  let p4 := move (flagsAt p3 (Flags.dec .q s.regs.rdx p3.flags) (addr base 64)) .rdx value (addr base 64)
  let p5 := memAt p4 m (addr base 68)
  let p6 := clear p5
  let t := {p6 with regs := {p6.regs with rsp := s.regs.rsp+8}, rip := returnAddress s}
  have image' := keepImage base p value s.mem image apart
  have p6Live : p6.ms = none := by
    simpa [p6, clear, Cpu.undefBit, p5, p4, p3, p2, p1, move, flagsAt, memAt] using live
  refine ⟨t, ?_, rfl, p6Live, rfl, rfl, rfl, ?_⟩
  · refine nextTraceAt 22 ⟨.lea .q .r8 {base := some .rsi, disp := 1}, 4⟩ image live pc (by decide)
      (by decide +kernel) (t := p1) rfl ?_ ?_
    · erw [lea s .r8 .rsi 1 4 live, pc]
      exact congrArg (move s .r8 i) (addr_add base 22 4)
    refine nextTraceAt 26 ⟨.bin .cmp .q (.reg .r8) (.reg .rdx), 3⟩ image live rfl (by decide)
      (by decide +kernel) (t := p2) rfl ?_ ?_
    · rw [cmp p1 .r8 .rdx 3 live]
      exact congrArg (flagsAt p1 (Flags.sub .q i s.regs.rdx s.flags)) (addr_add base 26 3)
    refine nextTraceAt 29 ⟨.jcc .ae 30, 2⟩ image live rfl (by decide)
      (by decide +kernel) (t := p3) rfl ?_ ?_
    · have cf : p2.flags.cf = false := by
        change (Flags.sub .q i s.regs.rdx s.flags).cf = false
        rw [carry]
        exact decide_eq_false (Nat.not_lt_of_ge done)
      have target : p2.rip + 2#64 + 30#64 = addr base 61 := by
        change addr base 29 + 2#64 + 30#64 = _
        unfold addr
        bv_omega
      simp [step, Cpu.stopped, show p2.ms = none from live, Op.lockIllegal, Cc.eval, cf,
        Cpu.setRipChecked, target, canon, p3]
    refine nextTraceAt 61 ⟨.un .dec .q (.reg .rdx), 3⟩ image live rfl (by decide)
      (by decide +kernel) (t := p4) rfl ?_ ?_
    · rw [decrement p3 live]
      change move (flagsAt p3 (Flags.dec .q s.regs.rdx p3.flags) (addr base 61+3)) .rdx value (addr base 61+3) = _
      rw [show addr base 61+3 = addr base 64 from addr_add base 61 3]
    refine nextTraceAt 64 ⟨.mov .q (.mem {base := some .rdi, disp := 72}) (.reg .rdx), 4⟩ image live rfl
      (by decide) (by decide +kernel) (t := p5) rfl ?_ ?_
    · erw [store p4 .rdx .rdi 72 4 live]
      exact congrArg (memAt p4 m) (addr_add base 64 4)
    refine nextTraceAt 68 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ image' live rfl (by decide)
      (by decide +kernel) (t := p6) rfl (clearStatus p5 live) ?_
    refine nextTraceAt 70 ⟨.ret, 1⟩ image' p6Live (addr_add base 68 2) (by decide)
      (by decide +kernel) (t := t) rfl ?_ (.nil _)
    have agree : p6.mem.readSize .q p6.regs.rsp = returnAddress s := retStore s p value stackApart
    rw [ret p6 p6Live (by rw [agree]; exact dest), agree]
    rfl
  · intro r h0 h1 h2 h3
    cases r <;> first | contradiction | rfl

theorem exit : ExitExpected := by
  intro base s image live pc canon dest done apart stackApart
  obtain ⟨t, trace, rest⟩ := exit_traced base s image live pc canon dest done apart stackApart
  exact ⟨t, traced_steps trace, rest⟩

end Quic.RangeRemove.X86_64
