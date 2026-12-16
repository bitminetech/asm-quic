import Proofs.QuicWinsockX86Fetch

namespace Quic.Winsock.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsX86} {k : Service} {p : Key} {s t u : Cpu} {es : List Event}


set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

def startup0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-456}, flags := Flags.sub .q s.regs.rsp 456 s.flags, rip := s.rip+7}

theorem startup0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 456), 7⟩ s = startup0 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, startup0, h0]
  all_goals try rfl

def startup1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 514}, rip := s.rip+5}

theorem startup1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rcx) (.imm 514), 5⟩ s = startup1 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, startup1, h0]
  all_goals try rfl

def startup2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+32}, rip := s.rip+5}

theorem startup2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ s = startup2 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, startup2, h0]
  all_goals try rfl

def startup3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+4218}

theorem startup3_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+4218) = true) :
    step ⟨.call (.rel 4218), 5⟩ s = startup3 s := by
  try simp at h1
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, startup3, h0, h1]
  all_goals try rfl

def startup4 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+5610)}

theorem startup4_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+5610)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5610})), 6⟩ s = startup4 s := by
  try simp at h1
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, startup4, h0, h1]
  all_goals try rfl

def startup5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .d s.regs.rax}, rip := s.rip+2}

theorem startup5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩ s = startup5 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, startup5, h0]
  all_goals try rfl

def startup6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+456}, flags := Flags.add .q s.regs.rsp 456 s.flags, rip := s.rip+7}

theorem startup6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 456), 7⟩ s = startup6 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, startup6, h0]
  all_goals try rfl

def startup7 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8}, rip := s.mem.readSize .q s.regs.rsp}

theorem startup7_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s = startup7 s := by
  try simp at h1
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, startup7, h0, h1]
  all_goals try rfl

def reset0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-88}, flags := Flags.sub .q s.regs.rsp 88 s.flags, rip := s.rip+4}

theorem reset0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ s = reset0 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset0, h0]
  all_goals try rfl

def reset1 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rsp+72) 0, rip := s.rip+8}

theorem reset1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.mem {base := some .rsp, disp := 72}) (.imm 0), 8⟩ s = reset1 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset1, h0]
  all_goals try rfl

def reset2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q s.regs.rdi}, rip := s.rip+3}

theorem reset2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩ s = reset2 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset2, h0]
  all_goals try rfl

def reset3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 0x9800000c}, rip := s.rip+5}

theorem reset3_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rdx) (.imm 0x9800000c), 5⟩ s = reset3 s := by
  suffices gen : ∀ v : Val, step ⟨.mov .d (.reg .rdx) (.imm v), 5⟩ s =
      {s with regs := {s.regs with rdx := Value.trunc .d v}, rip := s.rip+5} from gen 0x9800000c
  intro v
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset3, h0]
  all_goals try rfl

def reset4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+72}, rip := s.rip+5}

theorem reset4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .r8 {base := some .rsp, disp := 72}, 5⟩ s = reset4 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset4, h0]
  all_goals try rfl

def reset5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := 4}, rip := s.rip+6}

theorem reset5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .r9) (.imm 4), 6⟩ s = reset5 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset5, h0]
  all_goals try rfl

def reset6 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) 0, rip := s.rip+9}

theorem reset6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 0), 9⟩ s = reset6 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset6, h0]
  all_goals try rfl

def reset7 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 0, rip := s.rip+9}

theorem reset7_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩ s = reset7 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset7, h0]
  all_goals try rfl

def reset8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rsp+76}, rip := s.rip+5}

theorem reset8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rax {base := some .rsp, disp := 76}, 5⟩ s = reset8 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset8, h0]
  all_goals try rfl

def reset9 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rax, rip := s.rip+5}

theorem reset9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ s = reset9 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset9, h0]
  all_goals try rfl

def reset10 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) 0, rip := s.rip+9}

theorem reset10_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0), 9⟩ s = reset10 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset10, h0]
  all_goals try rfl

def reset11 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) 0, rip := s.rip+9}

theorem reset11_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.imm 0), 9⟩ s = reset11 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset11, h0]
  all_goals try rfl

def reset12 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+4142}

theorem reset12_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+4142) = true) :
    step ⟨.call (.rel 4142), 5⟩ s = reset12 s := by
  try simp at h1
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset12, h0, h1]
  all_goals try rfl

def reset13 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+5578)}

theorem reset13_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+5578)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5578})), 6⟩ s = reset13 s := by
  try simp at h1
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset13, h0, h1]
  all_goals try rfl

def reset14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .d s.regs.rax}, rip := s.rip+2}

theorem reset14_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩ s = reset14 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset14, h0]
  all_goals try rfl

def reset15 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax, rip := s.rip+3}

theorem reset15_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ s = reset15 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset15, h0]
  all_goals try rfl

def reset16 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem reset16_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = reset16 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset16, h0]
  all_goals try rfl

def reset17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+88}, flags := Flags.add .q s.regs.rsp 88 s.flags, rip := s.rip+4}

theorem reset17_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ s = reset17 s := by
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset17, h0]
  all_goals try rfl

def reset18 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8}, rip := s.mem.readSize .q s.regs.rsp}

theorem reset18_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s = reset18 s := by
  try simp at h1
  simp [step, Cpu.stopped, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask, Flags.addResult,
    Flags.subResult, allOnes, BitVec.and_assoc, Scale.toVal, BitVec.and_self, reset18, h0, h1]
  all_goals try rfl

end Quic.Winsock.X86_64
