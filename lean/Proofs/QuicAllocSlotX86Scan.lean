import Proofs.QuicAllocSlotX86Branch

namespace Quic.AllocSlot.X86_64

open X86 Registered
set_option linter.unusedSimpArgs false

def occupied (s : Cpu) : Val := s.mem.readSize .d (s.regs.r8 + 4)

def checkOccupied (s : Cpu) : Cpu :=
  flagsAt s (Flags.sub .d (occupied s) 0 s.flags) (s.rip + 5)

theorem checkOccupied_step (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .d (.mem {base := some .r8, disp := 4}) (.imm 0), 5⟩ s =
      checkOccupied s := by
  simp [checkOccupied, occupied, flagsAt, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc]

theorem checkOccupied_zero (s : Cpu) :
    (checkOccupied s).flags.zf = (Value.trunc .d (occupied s) == 0) := by
  simp [checkOccupied, flagsAt, Flags.sub, Flags.fromResult, Flags.subResult,
    Value.isZero, Value.trunc, Size.mask, BitVec.and_assoc]

def advanceSlot (s : Cpu) : Cpu :=
  move (flagsAt s (Flags.add .q s.regs.r8 s.regs.rdx s.flags) (s.rip+3))
    .r8 (s.regs.r8+s.regs.rdx) (s.rip+3)

theorem advanceSlot_step (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .r8) (.reg .rdx), 3⟩ s = advanceSlot s := by
  simp [move, flagsAt, advanceSlot, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags,
    Cpu.setRip, Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes64,
    Flags.addResult]

def decCount (s : Cpu) : Cpu :=
  move (flagsAt s (Flags.dec .q s.regs.rsi s.flags) (s.rip+3)) .rsi (s.regs.rsi-1) (s.rip+3)

theorem decCount_step (s : Cpu) (live : s.ms = none) :
    step ⟨.un .dec .q (.reg .rsi), 3⟩ s = decCount s := by
  simp [move, flagsAt, decCount, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes64, Flags.subResult]

theorem loopJump (s : Cpu) (live : s.ms = none) (dest : Val)
    (pc : s.rip + 2#64 + 18446744073709551596#64 = dest) (ok : canonical dest = true) :
    step ⟨.jmp (.rel (-20)), 2⟩ s = {s with rip := dest} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, pc, ok]

def checked (s : Cpu) (base : Val) : Cpu :=
  checkOccupied {testCount s with rip := addr base 14}

set_option maxHeartbeats 2000000 in
theorem check_steps (p : Public) (s : Cpu) (im : HasImage p.entry s.mem)
    (live : s.ms = none) (pc : s.rip = addr p.entry 9) (count : s.regs.rsi ≠ 0) :
    Steps p.entry [event p 9, event p 12, event p 14 (some (.read, s.regs.r8+4, 4))]
      s (checked s p.entry) := by
  let s1 := testCount s
  let s2 := {s1 with rip := addr p.entry 14}
  change Steps p.entry (observe p.entry 9 s :: observe p.entry 12 s1 :: observe p.entry 14 s2 :: []) s _
  have pc1 : s1.rip = addr p.entry 12 := by
    change s.rip + 3#64 = _
    rw [pc]
    exact addr_add _ 9 3
  refine nextAt 9 ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
    (by decide) im live pc (by decide) (by decide +kernel) (u := s1) (testCount_step s live) ?_
  refine nextAt 12 ⟨.jcc .e 58, 2⟩ (by decide) im live pc1 (by decide) (by decide +kernel) (u := s2) ?_ ?_
  · apply branchSkipped s1 live .e 58
    · change (testCount s).flags.zf = false
      rw [testCount_zero]
      exact beq_eq_false_iff_ne.mpr count
    · rw [pc1]
      exact addr_add _ 12 2
  exact nextAt 14 ⟨.bin .cmp .d (.mem {base := some .r8, disp := 4}) (.imm 0), 5⟩
    (by decide) im live rfl (by decide) (by decide +kernel) (checkOccupied_step s2 live) (.nil _)

def afterSkip (base : Val) (s : Cpu) : Cpu :=
  let advanced := advanceSlot {s with rip := addr base 21}
  {(decCount advanced) with rip := addr base 9}

set_option maxHeartbeats 2000000 in
theorem occupied_steps (p : Public) (s : Cpu) (im : HasImage p.entry s.mem)
    (live : s.ms = none) (pc : s.rip = addr p.entry 19) (busy : s.flags.zf = false)
    (canon : canonical (addr p.entry 9) = true) :
    Steps p.entry [event p 19, event p 21, event p 24, event p 27] s (afterSkip p.entry s) := by
  let q := {s with rip := addr p.entry 21}
  let u := advanceSlot q
  let t := decCount u
  have upc : u.rip = addr p.entry 24 := addr_add _ 21 3
  have tpc : t.rip = addr p.entry 27 := by
    change u.rip + 3#64 = _
    rw [upc]
    exact addr_add _ 24 3
  refine nextAt 19 ⟨.jcc .e 8, 2⟩ (by decide) im live pc (by decide) (by decide +kernel) (u := q) ?_ ?_
  · apply branchSkipped s live .e 8 _ busy
    rw [pc]
    exact addr_add _ 19 2
  refine nextAt 21 ⟨.bin .add .q (.reg .r8) (.reg .rdx), 3⟩ (by decide) im live rfl
    (by decide) (by decide +kernel) (u := u) (advanceSlot_step q live) ?_
  refine nextAt 24 ⟨.un .dec .q (.reg .rsi), 3⟩ (by decide) im live upc
    (by decide) (by decide +kernel) (u := t) (decCount_step u live) ?_
  refine nextAt 27 ⟨.jmp (.rel (-20)), 2⟩ (by decide) im live tpc (by decide) (by decide +kernel) ?_ (.nil _)
  apply loopJump t live _ _ canon
  rw [tpc]
  unfold addr
  bv_omega

end Quic.AllocSlot.X86_64
