import Expected.QuicRangeInsertX86Exit
import Proofs.QuicRangeInsertX86Entry

namespace Quic.RangeInsert.X86_64
open X86

private theorem aluAdd (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩ s =
      move (flagsAt s (Flags.add .q s.regs.rsi s.regs.rdi s.flags) (s.rip + 3)) .rsi
        (s.regs.rsi + s.regs.rdi) (s.rip + 3) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes, Flags.addResult]

private def shifted (s : Cpu) : Cpu :=
  let (cf, s) := s.undefBit
  let (ofl, s) := s.undefBit
  let (af, s) := s.undefBit
  let v := s.regs.rsi <<< (4 : Nat)
  move (flagsAt s (Flags.shiftFlags .shl .q s.regs.rsi v 4 cf ofl af s.flags) (s.rip + 4)) .rsi v (s.rip + 4)

private theorem aluShl (s : Cpu) (live : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rsi) (.imm8 4), 4⟩ s = shifted s := by
  simp [shifted, move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes, Flags.shiftCount]

theorem retStore (s : Cpu) (p v : Val) (apart : StackApart s p) :
    (s.mem.writeSize .q p v).readSize .q s.regs.rsp = returnAddress s := by
  unfold returnAddress Mem.readSize Mem.writeSize
  apply Mem.readN_congr
  intro i hi
  apply writeN_other
  exact apart _ hi
private theorem increment (s : Cpu) (live : s.ms = none) :
    step ⟨.un .inc .q (.reg .r8), 3⟩ s =
      move (flagsAt s (Flags.inc .q s.regs.r8 s.flags) (s.rip + 3))
        .r8 (s.regs.r8 + 1) (s.rip + 3) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes, Flags.addResult]

private theorem belowEqual (a b : Val) (f : Flags) :
    Cc.eval .be (Flags.sub .q a b f) = decide (a.toNat ≤ b.toNat) := by
  change ((Flags.sub .q a b f).cf || (Flags.sub .q a b f).zf) = _
  rw [carry, zeroFlag]
  by_cases lt : a.toNat < b.toNat
  · simp [lt, Nat.le_of_lt lt]
  · by_cases eqv : a = b
    · subst a
      simp
    · have nEq : a.toNat ≠ b.toNat := fun e => eqv (BitVec.eq_of_toNat_eq e)
      have gt : ¬ a.toNat ≤ b.toNat := by omega
      simp [lt, gt, beq_eq_false_iff_ne.mpr eqv]

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem exit_traced : ExitExpected := by
  intro base s image live pc canon dest done apartLo apartHi apartCount stackLo stackHi stackCount
  let a := slotBase s
  let countPtr := s.regs.rdi + 72
  let pn := s.regs.rdx
  let m₁ := s.mem.writeSize .q (a + 80) pn
  let m₂ := m₁.writeSize .q (a + 88) pn
  let m₃ := m₂.writeSize .q countPtr (s.regs.r8 + 1)
  let p₁ := flagsAt s (Flags.sub .q s.regs.r9 s.regs.rsi s.flags) (addr base 42)
  let p₂ := {p₁ with rip := addr base 75}
  let p₃ := shifted p₂
  let p₄ := move (flagsAt p₃ (Flags.add .q p₃.regs.rsi p₃.regs.rdi p₃.flags) (addr base 82)) .rsi a (addr base 82)
  let p₅ := memAt p₄ m₁ (addr base 86)
  let p₆ := memAt p₅ m₂ (addr base 90)
  let p₇ := move (flagsAt p₆ (Flags.inc .q s.regs.r8 p₆.flags) (addr base 93))
      .r8 (s.regs.r8 + 1) (addr base 93)
  let p₈ := memAt p₇ m₃ (addr base 97)
  let t := returned (clear p₈)
  have p₃live : p₃.ms = none := by simpa [p₃, shifted, Cpu.undefBit, move, flagsAt, p₂, p₁] using live
  have p₃pc : p₃.rip = addr base 79 := addr_add base 75 4
  have image₁ := keepImage base (a + 80) pn s.mem image apartLo
  have image₂ := keepImage base (a + 88) pn m₁ image₁ apartHi
  have image₃ := keepImage base countPtr (s.regs.r8 + 1) m₂ image₂ apartCount
  have ret₁ : returnAddress p₅ = returnAddress s := retStore s (a + 80) pn stackLo
  have ret₂ : returnAddress p₆ = returnAddress p₅ := retStore p₅ (a + 88) pn stackHi
  have ret₃ : returnAddress p₈ = returnAddress p₆ := retStore p₆ countPtr (s.regs.r8 + 1) stackCount
  have retEq : returnAddress p₈ = returnAddress s := ret₃.trans (ret₂.trans ret₁)
  have finalPC : t.rip = returnAddress s := retEq
  refine ⟨t, ?_, finalPC, rfl, rfl, p₃live, rfl, ?_⟩
  · refine nextTraceAt 39 ⟨.bin .cmp .q (.reg .r9) (.reg .rsi), 3⟩ image live pc (by decide)
      (by decide +kernel) (t := p₁) rfl ?_ ?_
    · rw [cmp s .r9 .rsi 3 live, pc]
      exact congrArg (flagsAt s (Flags.sub .q s.regs.r9 s.regs.rsi s.flags)) (addr_add base 39 3)
    refine nextTraceAt 42 ⟨.jcc .be 31, 2⟩ image live rfl (by decide)
      (by decide +kernel) (t := p₂) rfl ?_ ?_
    · apply jumpTaken p₁ live .be 31 (addr base 75) _ (by rw [BitVec.add_assoc]; exact addr_add base 42 33) canon
      change Cc.eval .be (Flags.sub .q s.regs.r9 s.regs.rsi s.flags) = true
      rw [belowEqual, decide_eq_true done]
    refine nextTraceAt 75 ⟨.shift .shl .q (.reg .rsi) (.imm8 4), 4⟩ image live rfl (by decide)
      (by decide +kernel) (t := p₃) rfl (aluShl p₂ live) ?_
    refine nextTraceAt 79 ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩ image p₃live p₃pc (by decide)
      (by decide +kernel) (t := p₄) rfl ?_ ?_
    · erw [aluAdd p₃ p₃live, p₃pc, show addr base 79 + 3 = addr base 82 from addr_add base 79 3]
      rfl
    refine nextTraceAt 82 ⟨.mov .q (.mem {base := some .rsi, disp := 80}) (.reg .rdx), 4⟩ image p₃live rfl (by decide)
      (by decide +kernel) (t := p₅) rfl ?_ ?_
    · erw [store p₄ .rdx .rsi 80 4 p₃live]
      exact congrArg (memAt p₄ m₁) (addr_add base 82 4)
    refine nextTraceAt 86 ⟨.mov .q (.mem {base := some .rsi, disp := 88}) (.reg .rdx), 4⟩ image₁ p₃live rfl (by decide)
      (by decide +kernel) (t := p₆) rfl ?_ ?_
    · erw [store p₅ .rdx .rsi 88 4 p₃live]
      exact congrArg (memAt p₅ m₂) (addr_add base 86 4)
    refine nextTraceAt 90 ⟨.un .inc .q (.reg .r8), 3⟩ image₂ p₃live rfl (by decide)
      (by decide +kernel) (t := p₇) rfl ?_ ?_
    · erw [increment p₆ p₃live, show p₆.rip + 3 = addr base 93 from addr_add base 90 3]
      rfl
    refine nextTraceAt 93 ⟨.mov .q (.mem {base := some .rdi, disp := 72}) (.reg .r8), 4⟩ image₂ p₃live rfl (by decide)
      (by decide +kernel) (t := p₈) rfl ?_ (discard_traced base p₈ image₃ p₃live rfl (retEq.symm ▸ dest))
    erw [store p₇ .r8 .rdi 72 4 p₃live]
    exact congrArg (memAt p₇ m₃) (addr_add base 93 4)
  · intro r h₀ h₁ h₂ h₃
    cases r <;> first | contradiction | rfl

end Quic.RangeInsert.X86_64
