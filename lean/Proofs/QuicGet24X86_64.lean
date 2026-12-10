import X86.Semantics

namespace Quic.Get24.X86_64

open X86

/-- First instruction of the x86-64 helper: `movzbl (%rdi), %eax`. -/
def loadFirst : Instr :=
  ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩

private theorem byte_mask (byte : BitVec 8) :
    byte.zeroExtend 64 &&& 255#64 = byte.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have bound := byte.isLt
  simp only [BitVec.toNat_and, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change byte.toNat &&& (2 ^ 8 - 1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bound]

/-- The first modeled instruction reads the first byte and zero-extends it.
This is a partial instruction lemma, not the function-level `equal` theorem. -/
theorem loadFirst_rax (s : Cpu) (live : s.ms = none) :
    (step loadFirst s).regs.rax = (s.mem.read s.regs.rdi).zeroExtend 64 := by
  simp [loadFirst, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, byte_mask]
  have bound := (s.mem.read s.regs.rdi).isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change (s.mem.read s.regs.rdi).toNat &&& (2 ^ 32 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

/-- The load advances RIP by its encoded length and leaves memory unchanged. -/
theorem loadFirst_control_memory (s : Cpu) (live : s.ms = none) :
    (step loadFirst s).rip = s.rip + 3#64 ∧ (step loadFirst s).mem = s.mem := by
  constructor <;>
    simp [loadFirst, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
      Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Regs.set,
      Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, byte_mask]

end Quic.Get24.X86_64
