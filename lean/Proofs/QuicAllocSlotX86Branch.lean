import Proofs.QuicAllocSlotX86Entry

namespace Quic.AllocSlot.X86_64

open X86 Registered

def flagsAt (s : Cpu) (f : Flags) (pc : Val) : Cpu :=
  {s with flags := f, rip := pc}

def writeAt (s : Cpu) (m : Mem) (pc : Val) : Cpu :=
  {s with mem := m, rip := pc}

theorem allOnes64 (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

set_option linter.unusedSimpArgs false

theorem branchTaken (s : Cpu) (live : s.ms = none) (cc : Cc) (delta dest : Val)
    (yes : cc.eval s.flags = true) (pc : s.rip + 2#64 + delta = dest)
    (canonicalDest : canonical dest = true) :
    step ⟨.jcc cc delta, 2⟩ s = {s with rip := dest} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, yes, Cpu.setRipChecked, pc, canonicalDest]

theorem branchSkipped (s : Cpu) (live : s.ms = none) (cc : Cc) (delta dest : Val)
    (no : cc.eval s.flags = false) (pc : s.rip + 2#64 = dest) :
    step ⟨.jcc cc delta, 2⟩ s = {s with rip := dest} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, no, Cpu.setRip, pc]

theorem retireReturn (s : Cpu) (live : s.ms = none)
    (dest : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, dest, Value.writeView]

def testCount (s : Cpu) : Cpu :=
  let (af, q) := s.undefBit
  flagsAt q (Flags.logic .q s.regs.rsi af q.flags) (s.rip + 3)

theorem testCount_step (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩ s = testCount s := by
  simp [testCount, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Regs.get, Value.trunc, Size.mask, allOnes64]

theorem testCount_zero (s : Cpu) : (testCount s).flags.zf = (s.regs.rsi == 0) := by
  simp [testCount, flagsAt, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc,
    Size.mask, allOnes64, Cpu.undefBit]

theorem exhaustedStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ s = move s .rax 1 (s.rip+5) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask, Value.writeView]

def failed (s : Cpu) (base : Val) : Cpu :=
  let tested := testCount s
  let q := move {tested with rip := addr base 72} .rax 1 (addr base 77)
  {q with regs := {q.regs with rsp := s.regs.rsp+8}, rip := s.mem.readSize .q s.regs.rsp}

set_option maxHeartbeats 2000000 in
theorem exhausted_steps (p : Public) (s : Cpu) (im : HasImage p.entry s.mem)
    (live : s.ms = none) (pc : s.rip = addr p.entry 9) (count : s.regs.rsi = 0)
    (stack : s.regs.rsp = p.stack) (target : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (dest : canonical (addr p.entry 72) = true) :
    Steps p.entry [event p 9, event p 12, event p 72, event p 77 (some (.read, p.stack, 8))]
      s (failed s p.entry) := by
  let s1 := testCount s
  let s2 := {s1 with rip := addr p.entry 72}
  let s3 := move s2 .rax 1 (addr p.entry 77)
  rw [← stack]
  change Steps p.entry (observe p.entry 9 s :: observe p.entry 12 s1 ::
    observe p.entry 72 s2 :: observe p.entry 77 s3 :: []) s _
  have s1pc : s1.rip = addr p.entry 12 := by
    change s.rip + 3#64 = _
    rw [pc]
    exact addr_add _ 9 3
  refine nextAt 9 ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
    (by decide) im live pc (by decide) (by decide +kernel) (u := s1) (testCount_step s live) ?_
  refine nextAt 12 ⟨.jcc .e 58, 2⟩ (by decide) im live s1pc (by decide)
    (by decide +kernel) (u := s2) ?_ ?_
  · apply branchTaken s1 live .e 58 _ _ _ dest
    · change (testCount s).flags.zf = true
      rw [testCount_zero, count]
      decide
    · rw [s1pc]
      rw [show addr p.entry 12 + 2#64 = addr p.entry 14 from addr_add _ 12 2]
      exact addr_add _ 14 58
  refine nextAt 72 ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ (by decide) im live rfl
    (by decide) (by decide +kernel) (u := s3) ?_ ?_
  · rw [exhaustedStatus s2 live]
    exact congrArg (move s2 .rax 1) (addr_add _ 72 5)
  refine nextAt 77 ⟨.ret, 1⟩ (by decide) im live rfl (by decide) (by decide +kernel) ?_ (.nil _)
  exact retireReturn s3 live target

end Quic.AllocSlot.X86_64
