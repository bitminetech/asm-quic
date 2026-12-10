import Models.QuicPut16X86_64

namespace Quic.Put16.X86_64
open X86

/-- The recorded offsets are covered by the scoped decoder. -/
theorem decode_bytes : offsets.map (fun off => decode (bytes.drop off)) = instructions.map some := by
  decide +kernel

/-- The first instruction reads four input bytes into ECX. -/
theorem load_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .d (.reg .rcx) (.mem {base := some .rdi}), 2⟩ s
    after.regs = { s.regs with rcx := (s.mem.readSize .d s.regs.rdi) &&& 0xffffffff#64 } ∧
    after.rip = s.rip + 2#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, Value.trunc, Size.mask]

/-- Rotating the low word uses the pinned x86 rotate operation. -/
theorem rotate_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.rot .rol .w (.reg .rcx) (.imm8 8), 4⟩ s
    after.regs.rcx = Value.writeView .w s.regs.rcx
      (Flags.rotResult .rol .w (Value.trunc .w s.regs.rcx) s.flags.cf 8) ∧
    after.mem = s.mem ∧ after.rip = s.rip + 4#64 ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Flags.rotMasked, Flags.rotReduced,
    Size.bits, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set]

end Quic.Put16.X86_64
