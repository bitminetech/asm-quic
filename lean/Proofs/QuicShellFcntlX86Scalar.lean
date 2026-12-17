import Proofs.QuicShellFcntlX86Fetch

namespace Quic.ShellFcntl.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .macosX86} {p : Key} {s t u : Cpu} {es : List Event}


set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

def op0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, flags := Flags.sub .q s.regs.rsp 8 s.flags, rip := s.rip+4}

theorem op0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ s = op0 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op0, h0]
  all_goals try rfl

def op1 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rsi, rip := s.rip+4}

theorem op1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi), 4⟩ s = op1 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op1, h0]
  all_goals try rfl

def op2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rdi+16)}, rip := s.rip+4}

theorem op2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 16}), 4⟩ s = op2 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op2, h0]
  all_goals try rfl

def op3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rdi+8)}, rip := s.rip+4}

theorem op3_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := 8}), 4⟩ s = op3 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op3, h0]
  all_goals try rfl

def op4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q s.regs.rdi}, rip := s.rip+3}

theorem op4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi}), 3⟩ s = op4 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op4, h0]
  all_goals try rfl

def op5 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = op5 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op5, h0]
  all_goals try rfl

def op6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+42636}

theorem op6_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+42636) = true) :
    step ⟨.call (.rel 42636), 5⟩ s = op6 s := by
  try simp at h1
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op6, h0, h1]
  all_goals try rfl

def op7 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+30172)}

theorem op7_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+30172)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30172})), 6⟩ s = op7 s := by
  try simp at h1
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op7, h0, h1]
  all_goals try rfl

def op8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q s.regs.rsp}, rip := s.rip+4}

theorem op8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ s = op8 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op8, h0]
  all_goals try rfl

def op9 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .d s.regs.rax}, rip := s.rip+2}

theorem op9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩ s = op9 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op9, h0]
  all_goals try rfl

def op10 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rcx s.regs.rax, rip := s.rip+3}

theorem op10_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩ s = op10 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op10, h0]
  all_goals try rfl

def op11 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op11_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = op11 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op11, h0]
  all_goals try rfl

def op12 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8}, flags := Flags.add .q s.regs.rsp 8 s.flags, rip := s.rip+4}

theorem op12_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ s = op12 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op12, h0]
  all_goals try rfl

def op13 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8}, rip := s.mem.readSize .q s.regs.rsp}

theorem op13_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s = op13 s := by
  try simp at h1
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op13, h0, h1]
  all_goals try rfl

end Quic.ShellFcntl.X86_64
