import Proofs.QuicDerSigPutX86_64Execution

set_option maxHeartbeats 450000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerSigPut.X86_64

open X86
open Quic.Baseline (Address)
open Quic.DerIntPut (Access address)
open Quic.DerIntPut.X86_64 (atPC write store arithmetic logical returned)

def jumpCall (s : Cpu) (ret dest : Address) : Cpu :=
  { s with regs := s.regs.set .rsp (s.regs.rsp - 8), rip := dest,
           mem := s.mem.writeSize .q (s.regs.rsp - 8) ret }

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 4 (arithmetic s .sub .q .rsp 40)
  | 1 => atPC base 8 (store s .q s.regs.rsp s.regs.rdi)
  | 2 => atPC base 13 (store s .q (s.regs.rsp + 8) s.regs.rsi)
  | 3 => atPC base 18 (store s .q (s.regs.rsp + 16) s.regs.rdx)
  | 4 => atPC base 22 (arithmetic s .add .q .rsi 2)
  | 5 => atPC base 27 (write s .rdx (s.regs.rsp + 24))
  | 6 => jumpCall s (address base 32) (base - 96)
  | 7 => atPC base 36 (write s .rdi (s.mem.readSize .q s.regs.rsp))
  | 8 => atPC base 40 (arithmetic s .add .q .rdi 32)
  | 9 => atPC base 45 (write s .rsi (s.mem.readSize .q (s.regs.rsp + 8)))
  | 10 => atPC base 50 (write s .rax (s.mem.readSize .q (s.regs.rsp + 24)))
  | 11 => atPC base 55 (write s .rsi (s.regs.rsi + s.regs.rax + 2))
  | 12 => atPC base 60 (write s .rdx (s.regs.rsp + 32))
  | 13 => jumpCall s (address base 65) (base - 96)
  | 14 => atPC base 70 (write s .rax (s.mem.readSize .q (s.regs.rsp + 24)))
  | 15 => atPC base 75 (arithmetic s .add .q .rax (s.mem.readSize .q (s.regs.rsp + 32)))
  | 16 => atPC base 80 (write s .rsi (s.mem.readSize .q (s.regs.rsp + 8)))
  | 17 => atPC base 83 (store s .b s.regs.rsi 0x30)
  | 18 => atPC base 86 (store s .b (s.regs.rsi + 1) s.regs.rax)
  | 19 => atPC base 90 (arithmetic s .add .q .rax 2)
  | 20 => atPC base 95 (write s .rdx (s.mem.readSize .q (s.regs.rsp + 16)))
  | 21 => atPC base 98 (store s .q s.regs.rdx s.regs.rax)
  | 22 => atPC base 100 (write (logical s 0) .rax 0)
  | 23 => atPC base 104 (arithmetic s .add .q .rsp 40)
  | 24 => returned s
  | _ => s

private theorem mask64 (n : Address) : n &&& 18446744073709551615#64 = n := by
  change n &&& BitVec.allOnes 64 = n
  exact BitVec.and_allOnes

private theorem step0 (base : Address) (s : Cpu)
    (pc : s.rip = base + 0#64) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ s = scalar base s 0 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step1 (base : Address) (s : Cpu)
    (pc : s.rip = base + 4#64) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ s = scalar base s 1 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step2 (base : Address) (s : Cpu)
    (pc : s.rip = base + 8#64) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩ s = scalar base s 2 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step3 (base : Address) (s : Cpu)
    (pc : s.rip = base + 13#64) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩ s = scalar base s 3 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step4 (base : Address) (s : Cpu)
    (pc : s.rip = base + 18#64) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsi) (.imm 2), 4⟩ s = scalar base s 4 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step5 (base : Address) (s : Cpu)
    (pc : s.rip = base + 22#64) (live : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩ s = scalar base s 5 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step6 (base : Address) (s : Cpu)
    (pc : s.rip = base + 27#64) (live : s.ms = none)
    (target : canonical (base - 96) = true) :
    step ⟨.call (.rel (-128)), 5⟩ s = scalar base s 6 := by
  have atTarget : base + 27#64 + 5#64 + (-128 : Address) = base - 96 := by bv_omega
  have canon : canonical (s.rip + 5#64 + (-128 : Address)) = true := by
    rw [pc, atTarget]
    exact target
  simp [scalar, step, Cpu.stopped, live, canon, Cpu.push, Cpu.setReg, Cpu.setRip,
    jumpCall, pc, address, atTarget, Value.writeView, Value.trunc, Regs.set, Size.mask,
    Cpu.writeMem, BitVec.add_assoc]
  have delta : base + 18446744073709551520#64 = base - 96 := by bv_omega
  rw [delta, target]
  rfl

private theorem step7 (base : Address) (s : Cpu)
    (pc : s.rip = base + 32#64) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ s = scalar base s 7 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step8 (base : Address) (s : Cpu)
    (pc : s.rip = base + 36#64) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rdi) (.imm 32), 4⟩ s = scalar base s 8 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step9 (base : Address) (s : Cpu)
    (pc : s.rip = base + 40#64) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ s = scalar base s 9 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step10 (base : Address) (s : Cpu)
    (pc : s.rip = base + 45#64) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ s = scalar base s 10 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step11 (base : Address) (s : Cpu)
    (pc : s.rip = base + 50#64) (live : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsi, index := some .rax, disp := 2}, 5⟩ s = scalar base s 11 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step12 (base : Address) (s : Cpu)
    (pc : s.rip = base + 55#64) (live : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ s = scalar base s 12 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step13 (base : Address) (s : Cpu)
    (pc : s.rip = base + 60#64) (live : s.ms = none)
    (target : canonical (base - 96) = true) :
    step ⟨.call (.rel (-161)), 5⟩ s = scalar base s 13 := by
  have atTarget : base + 60#64 + 5#64 + (-161 : Address) = base - 96 := by bv_omega
  have canon : canonical (s.rip + 5#64 + (-161 : Address)) = true := by
    rw [pc, atTarget]
    exact target
  simp [scalar, step, Cpu.stopped, live, canon, Cpu.push, Cpu.setReg, Cpu.setRip,
    jumpCall, pc, address, atTarget, Value.writeView, Value.trunc, Regs.set, Size.mask,
    Cpu.writeMem, BitVec.add_assoc]
  have delta : base + 18446744073709551520#64 = base - 96 := by bv_omega
  rw [delta, target]
  rfl

private theorem step14 (base : Address) (s : Cpu)
    (pc : s.rip = base + 65#64) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ s = scalar base s 14 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step15 (base : Address) (s : Cpu)
    (pc : s.rip = base + 70#64) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ s = scalar base s 15 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step16 (base : Address) (s : Cpu)
    (pc : s.rip = base + 75#64) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ s = scalar base s 16 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step17 (base : Address) (s : Cpu)
    (pc : s.rip = base + 80#64) (live : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rsi}) (.imm 0x30), 3⟩ s = scalar base s 17 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step18 (base : Address) (s : Cpu)
    (pc : s.rip = base + 83#64) (live : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rsi, disp := 1}) (.reg .rax), 3⟩ s = scalar base s 18 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step19 (base : Address) (s : Cpu)
    (pc : s.rip = base + 86#64) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.imm 2), 4⟩ s = scalar base s 19 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step20 (base : Address) (s : Cpu)
    (pc : s.rip = base + 90#64) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ s = scalar base s 20 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step21 (base : Address) (s : Cpu)
    (pc : s.rip = base + 95#64) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ s = scalar base s 21 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step22 (base : Address) (s : Cpu)
    (pc : s.rip = base + 98#64) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = scalar base s 22 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step23 (base : Address) (s : Cpu)
    (pc : s.rip = base + 100#64) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s = scalar base s 23 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

private theorem step24 (base : Address) (s : Cpu)
    (pc : s.rip = base + 104#64) (live : s.ms = none)
    (ret : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s = scalar base s 24 := by
  simp [scalar, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set, Ea.addr,
    Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.shiftCount, atPC,
    Quic.DerIntPut.X86_64.reg, Quic.DerIntPut.X86_64.cmp, write, logical, arithmetic, store,
    returned, jumpCall, pc, address, BitVec.add_assoc, BitVec.and_assoc, Scale.toVal, ret,
    Flags.addResult, Flags.subResult, mask64]
  all_goals try rfl

theorem scalarStep (base : Address) (s : Cpu) (i : Fin table.length)
    (pc : s.rip = address base (offset i)) (live : s.ms = none)
    (target : canonical (base - 96) = true)
    (ret : i.val = 24 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (inst i) s = scalar base s i.val := by
  obtain ⟨n, hn⟩ := i
  change n < 25 at hn
  have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
      n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by
    omega
  rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact step0 base s pc live
  · exact step1 base s pc live
  · exact step2 base s pc live
  · exact step3 base s pc live
  · exact step4 base s pc live
  · exact step5 base s pc live
  · exact step6 base s pc live target
  · exact step7 base s pc live
  · exact step8 base s pc live
  · exact step9 base s pc live
  · exact step10 base s pc live
  · exact step11 base s pc live
  · exact step12 base s pc live
  · exact step13 base s pc live target
  · exact step14 base s pc live
  · exact step15 base s pc live
  · exact step16 base s pc live
  · exact step17 base s pc live
  · exact step18 base s pc live
  · exact step19 base s pc live
  · exact step20 base s pc live
  · exact step21 base s pc live
  · exact step22 base s pc live
  · exact step23 base s pc live
  · exact step24 base s pc live (ret rfl)

theorem executesStep (base integer : Address) (s : Cpu) (i : Fin table.length)
    (image : HasImage base s.mem) (live : s.ms = none) (pc : s.rip = address base (offset i))
    (canonicalTarget : canonical (base - 96) = true)
    (canonicalReturn : i.val = 24 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Executes base integer [observe (inst i) s] s (scalar base s i.val) := by
  rw [← scalarStep base s i pc live canonicalTarget canonicalReturn]
  exact .next live (fetchImage image i pc) (.stop _)

end Quic.DerSigPut.X86_64
