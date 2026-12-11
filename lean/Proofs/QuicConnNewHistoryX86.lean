import Expected.QuicConnNewHistoryX86

namespace Quic.ConnNew.X86_64

open X86

set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem descriptor_decode : DecodeExpected := by
  unfold DecodeExpected
  decide +kernel

private theorem allOnes (value : Val) : value &&& Size.q.mask = value := by
  exact BitVec.and_allOnes

theorem descriptor_memory : MemoryExpected := by
  intro s running
  simp [descriptorInstructions, descriptorAddress, step, Cpu.stopped, running,
    Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.writeMem, Cpu.undefBit,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Size.mask, Value.writeView, allOnes,
    Flags.addResult, Flags.shiftCount, BitVec.and_allOnes, BitVec.add_assoc]
  constructor <;> ac_rfl

end Quic.ConnNew.X86_64
