import Std.Tactic.BVDecide

import Requirements.QuicVlenX86_64
import Proofs.QuicVlenReference

namespace Quic.Vlen.X86_64
open X86

theorem load_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s
    after.regs = {s.regs with rdx := s.mem.readSize .q s.regs.rdi} ∧
    after.rip = s.rip + 3 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView]

theorem store_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ s
    after.mem = s.mem.writeSize .q s.regs.rsi s.regs.rax ∧
    after.rip = s.rip + 3 ∧ after.regs = s.regs ∧ after.ms = none := by
  have mask (x : BitVec 64) : x &&& 18446744073709551615#64 = x := by bv_decide
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Regs.get, Ea.addr, Ea.offset, Value.trunc, Size.mask, mask]

#print axioms load_effect
#print axioms store_effect
end Quic.Vlen.X86_64
