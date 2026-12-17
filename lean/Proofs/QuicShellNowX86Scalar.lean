import Proofs.QuicShellNowX86Fetch

namespace Quic.ShellNow.X86_64
open Quic.Baseline
open Quic.Winsock (plus reads)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Quic.Winsock.X86_64 (CoreKeep ABI)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsX86} {p : Key} {s t u : Cpu} {es : List Event}


set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

def op0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-56}, flags := Flags.sub .q s.regs.rsp 56 s.flags, rip := s.rip+4}

theorem op0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ s = op0 s := by
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op0, h0]
  all_goals try rfl

def op1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+32}, rip := s.rip+5}

theorem op1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rcx {base := some .rsp, disp := 32}, 5⟩ s = op1 s := by
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op1, h0]
  all_goals try rfl

def op2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+3954}

theorem op2_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+3954) = true) :
    step ⟨.call (.rel 3954), 5⟩ s = op2 s := by
  try simp at h1
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op2, h0, h1]
  all_goals try rfl

def op3 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+5498)}

theorem op3_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+5498)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5498})), 6⟩ s = op3 s := by
  try simp at h1
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op3, h0, h1]
  all_goals try rfl

def op4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+40}, rip := s.rip+5}

theorem op4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ s = op4 s := by
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op4, h0]
  all_goals try rfl

def op5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+3960}

theorem op5_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+3960) = true) :
    step ⟨.call (.rel 3960), 5⟩ s = op5 s := by
  try simp at h1
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op5, h0, h1]
  all_goals try rfl

def op6 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+5490)}

theorem op6_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+5490)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5490})), 6⟩ s = op6 s := by
  try simp at h1
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op6, h0, h1]
  all_goals try rfl

def op7 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+32)}, rip := s.rip+5}

theorem op7_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ s = op7 s := by
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op7, h0]
  all_goals try rfl

def op8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 1000000}, rip := s.rip+5}

theorem op8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rcx) (.imm 1000000), 5⟩ s = op8 s := by
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op8, h0]
  all_goals try rfl

def op9 (s : Cpu) : Cpu :=
  let pair := Value.mulPair .q s.regs.rax s.regs.rcx
  {s.undefBit.2.undefBit.2.undefBit.2.undefBit.2 with
    regs := {s.regs with rax := pair.1, rdx := pair.2},
    flags := Flags.mulFlags (Value.mulOverflow .q s.regs.rax s.regs.rcx) s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+3}

theorem op9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.muldiv .mul .q (.reg .rcx), 3⟩ s = op9 s := by
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op9, h0]
  all_goals try rfl

def op10 (s : Cpu) : Cpu :=
  let pair := (Value.divPairU .q s.regs.rdx s.regs.rax (s.mem.readSize .q (s.regs.rsp+40))).getD (0,0)
  {s.undefBit.2.undefBit.2.undefBit.2.undefBit.2.undefBit.2.undefBit.2 with
    regs := {s.regs with rax := pair.1, rdx := pair.2},
    flags := Flags.divFlags s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+5}

theorem op10_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : ∃ pair, Value.divPairU .q s.regs.rdx s.regs.rax (s.mem.readSize .q (s.regs.rsp+40)) = some pair) :
    step ⟨.muldiv .div .q (.mem {base := some .rsp, disp := 40}), 5⟩ s = op10 s := by
  obtain ⟨⟨q,r⟩,h1⟩ := h1
  simp at h1
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op10, h0, h1]
  all_goals try rfl

def op11 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rdi s.regs.rax, rip := s.rip+3}

theorem op11_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩ s = op11 s := by
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op11, h0]
  all_goals try rfl

def op12 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op12_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = op12 s := by
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op12, h0]
  all_goals try rfl

def op13 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+56}, flags := Flags.add .q s.regs.rsp 56 s.flags, rip := s.rip+4}

theorem op13_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ s = op13 s := by
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op13, h0]
  all_goals try rfl

def op14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8}, rip := s.mem.readSize .q s.regs.rsp}

theorem op14_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s = op14 s := by
  try simp at h1
  simp [step, Cpu.stopped, Cpu.mdHi, Cpu.setMdPair, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, op14, h0, h1]
  all_goals try rfl

end Quic.ShellNow.X86_64
