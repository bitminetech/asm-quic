import Models.QuicPut24X86_64

namespace Quic.Put24.X86_64
open X86

/-- The first instruction loads the portable input word. -/
theorem load_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩ s
    after.regs = { s.regs with rcx := s.mem.readSize .q s.regs.rdi } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView]




/-- Copying ECX into EAX zero-extends the low word. -/
theorem copy_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .d (.reg .rax) (.reg .rcx), 2⟩ s
    after.regs = { s.regs with rax := s.regs.rcx &&& 0xffffffff#64 } ∧
    after.rip = s.rip + 2#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, BitVec.and_assoc]

/-- A 32-bit logical right shift retains the shifted low word in RAX. -/
theorem shift16_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.shift .shr .d (.reg .rax) (.imm8 16), 3⟩ s
    after.regs = { s.regs with rax := ((s.regs.rax.truncate 32 >>> 16).zeroExtend 64) } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.getReg,
    Regs.get, Value.trunc, Size.mask, Flags.shiftCount, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView]
  congr 1
  have mask (i : Nat) : (4294967295#64).getLsbD i = decide (i < 32) := by
    change (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD i = _
    rw [BitVec.getLsbD_ofNat]
    change (decide (i < 64) && Nat.testBit (2 ^ 32 - 1) i) = decide (i < 32)
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h : i < 32 <;> simp [h, show i < 32 → i < 64 by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, mask]
  intro _
  by_cases h : 16 + i < 32
  · simp [h, show i < 32 by omega, show 16 + i < 64 by omega]
  · simp [h]

/-- A 32-bit logical right shift retains the shifted low word in RAX. -/
theorem shift8_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.shift .shr .d (.reg .rax) (.imm8 8), 3⟩ s
    after.regs = { s.regs with rax := ((s.regs.rax.truncate 32 >>> 8).zeroExtend 64) } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.getReg,
    Regs.get, Value.trunc, Size.mask, Flags.shiftCount, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView]
  congr 1
  have mask (i : Nat) : (4294967295#64).getLsbD i = decide (i < 32) := by
    change (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD i = _
    rw [BitVec.getLsbD_ofNat]
    change (decide (i < 64) && Nat.testBit (2 ^ 32 - 1) i) = decide (i < 32)
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h : i < 32 <;> simp [h, show i < 32 → i < 64 by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, mask]
  intro _
  by_cases h : 8 + i < 32
  · simp [h, show i < 32 by omega, show 8 + i < 64 by omega]
  · simp [h]

/-- A byte store changes the selected output byte and advances the IP. -/
theorem store_effect (s : Cpu) (running : s.ms = none) (offset : Val) (length : Nat) :
    let after := step ⟨.mov .b (.mem (output offset)) (.reg .rax), length⟩ s
    after.mem = s.mem.write (s.regs.rsi + offset) (s.regs.rax.setWidth 8) ∧
    after.rip = s.rip + BitVec.ofNat 64 length ∧ after.regs = s.regs ∧ after.ms = none := by
  have low (v : BitVec 64) : (v &&& 255#64).setWidth 8 = v.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
    change (v.toNat &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Regs.get, output, Ea.addr, Ea.offset, Mem.writeSize, Mem.writeN, Value.trunc,
    Size.mask, low]


/-- The final byte store uses the low byte of RCX. -/
theorem store_last_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .b (.mem (output 2)) (.reg .rcx), 3⟩ s
    after.mem = s.mem.write (s.regs.rsi + 2) (s.regs.rcx.setWidth 8) ∧
    after.rip = s.rip + 3#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  have low (v : BitVec 64) : (v &&& 255#64).setWidth 8 = v.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
    change (v.toNat &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Regs.get, output, Ea.addr, Ea.offset, Mem.writeSize, Mem.writeN, Value.trunc,
    Size.mask, low]

/-- Clearing EAX returns success without a memory access. -/
theorem status_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s
    after.regs = { s.regs with rax := 0 } ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
    Flags.logic, Flags.fromResult]

/-- Return reads the caller's stack continuation and restores the stack pointer. -/
theorem return_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let after := step ⟨.ret, 1⟩ s
    after.rip = s.mem.readSize .q s.regs.rsp ∧ after.mem = s.mem ∧
    after.regs = { s.regs with rsp := s.regs.rsp + 8 } ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]

end Quic.Put24.X86_64
