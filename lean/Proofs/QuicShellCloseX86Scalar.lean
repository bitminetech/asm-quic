import Proofs.QuicShellCloseX86Fetch

namespace Quic.ShellClose.X86_64
open Quic.Baseline
open X86

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

def op53 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.rbx), rip := s.rip+1}

theorem op53_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.push .q (.reg .rbx), 1⟩ s = op53 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op53,h0]
  all_goals try rfl

def op55 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.rbp), rip := s.rip+1}

theorem op55_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.push .q (.reg .rbp), 1⟩ s = op55 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op55,h0]
  all_goals try rfl

def op4154 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.r12), rip := s.rip+2}

theorem op4154_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.push .q (.reg .r12), 2⟩ s = op4154 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4154,h0]
  all_goals try rfl

def op4155 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.r13), rip := s.rip+2}

theorem op4155_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.push .q (.reg .r13), 2⟩ s = op4155 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4155,h0]
  all_goals try rfl

def op4156 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.r14), rip := s.rip+2}

theorem op4156_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.push .q (.reg .r14), 2⟩ s = op4156 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4156,h0]
  all_goals try rfl

def op4157 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.r15), rip := s.rip+2}

theorem op4157_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.push .q (.reg .r15), 2⟩ s = op4157 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4157,h0]
  all_goals try rfl

def op4883ec08 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, flags := Flags.sub .q s.regs.rsp 8 s.flags, rip := s.rip+4}

theorem op4883ec08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ s = op4883ec08 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4883ec08,h0]
  all_goals try rfl

def op4989fc (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi}, rip := s.rip+3}

theorem op4989fc_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ s = op4989fc s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4989fc,h0]
  all_goals try rfl

def op8b6f08 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := Value.trunc .d (s.mem.readSize .d (s.regs.rdi+8))}, rip := s.rip+3}

theorem op8b6f08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rbp) (.mem {base := some .rdi, disp := 8}), 3⟩ s = op8b6f08 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op8b6f08,h0]
  all_goals try rfl

def op488d5f10 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rdi+16}, rip := s.rip+4}

theorem op488d5f10_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rbx {base := some .rdi, disp := 16}, 4⟩ s = op488d5f10 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op488d5f10,h0]
  all_goals try rfl

def op85ed (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rbp) s.undefBit.1 s.flags, rip := s.rip+2}

theorem op85ed_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .d (.reg .rbp) (.reg .rbp), 2⟩ s = op85ed s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op85ed,h0]
  all_goals try rfl

def op7416 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+(22)) else {s with rip := s.rip+2}

theorem op7416_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 22, 2⟩ s = op7416 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op7416,h0]
  all_goals try rfl

def op488b3b (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q s.regs.rbx}, rip := s.rip+3}

theorem op488b3b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx}), 3⟩ s = op488b3b s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op488b3b,h0]
  all_goals try rfl

def opb803000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 3}, rip := s.rip+5}

theorem opb803000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 3), 5⟩ s = opb803000000 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opb803000000,h0]
  all_goals try rfl

def op48894308 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+8) s.regs.rax, rip := s.rip+4}

theorem op48894308_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ s = op48894308 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op48894308,h0]
  all_goals try rfl

def op4883c328 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rbx+40}, flags := Flags.add .q s.regs.rbx 40 s.flags, rip := s.rip+4}

theorem op4883c328_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbx) (.imm 40), 4⟩ s = op4883c328 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4883c328,h0]
  all_goals try rfl

def opffcd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := Value.trunc .d (Value.trunc .d s.regs.rbp - 1)}, flags := Flags.dec .d (Value.trunc .d s.regs.rbp) s.flags, rip := s.rip+2}

theorem opffcd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.un .dec .d (.reg .rbp), 2⟩ s = opffcd s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opffcd,h0]
  all_goals try rfl

def op75ea (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+(-22)) else {s with rip := s.rip+2}

theorem op75ea_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne (-22), 2⟩ s = op75ea s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op75ea,h0]
  all_goals try rfl

def op31c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = op31c0 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op31c0,h0]
  all_goals try rfl

def op4989442408 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+8) s.regs.rax, rip := s.rip+5}

theorem op4989442408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rax), 5⟩ s = op4989442408 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4989442408,h0]
  all_goals try rfl

def op4883c408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8}, flags := Flags.add .q s.regs.rsp 8 s.flags, rip := s.rip+4}

theorem op4883c408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ s = op4883c408 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4883c408,h0]
  all_goals try rfl

def op415f (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, r15 := s.mem.readSize .q s.regs.rsp}, rip := s.rip+2}

theorem op415f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.pop .q (.reg .r15), 2⟩ s = op415f s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op415f,h0]
  all_goals try rfl

def op415e (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, r14 := s.mem.readSize .q s.regs.rsp}, rip := s.rip+2}

theorem op415e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.pop .q (.reg .r14), 2⟩ s = op415e s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op415e,h0]
  all_goals try rfl

def op415d (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, r13 := s.mem.readSize .q s.regs.rsp}, rip := s.rip+2}

theorem op415d_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.pop .q (.reg .r13), 2⟩ s = op415d s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op415d,h0]
  all_goals try rfl

def op415c (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, r12 := s.mem.readSize .q s.regs.rsp}, rip := s.rip+2}

theorem op415c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.pop .q (.reg .r12), 2⟩ s = op415c s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op415c,h0]
  all_goals try rfl

def op5d (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, rbp := s.mem.readSize .q s.regs.rsp}, rip := s.rip+1}

theorem op5d_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.pop .q (.reg .rbp), 1⟩ s = op5d s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op5d,h0]
  all_goals try rfl

def op5b (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, rbx := s.mem.readSize .q s.regs.rsp}, rip := s.rip+1}

theorem op5b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.pop .q (.reg .rbx), 1⟩ s = op5b s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op5b,h0]
  all_goals try rfl

def opc3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8}, rip := s.mem.readSize .q s.regs.rsp}

theorem opc3_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s = opc3 s := by
  try simp at h1
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opc3,h0,h1]
  all_goals try rfl

def op7413 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+(19)) else {s with rip := s.rip+2}

theorem op7413_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 19, 2⟩ s = op7413 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op7413,h0]
  all_goals try rfl

def ope8d6a00000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+41174}

theorem ope8d6a00000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+41174) = true) :
    step ⟨.call (.rel 41174), 5⟩ s = ope8d6a00000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope8d6a00000,h0,h1]
  all_goals try rfl

def op894308 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rbx+8) (Value.trunc .d s.regs.rax), rip := s.rip+3}

theorem op894308_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.mem {base := some .rbx, disp := 8}) (.reg .rax), 3⟩ s = op894308 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op894308,h0]
  all_goals try rfl

def op75ed (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+(-19)) else {s with rip := s.rip+2}

theorem op75ed_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne (-19), 2⟩ s = op75ed s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op75ed,h0]
  all_goals try rfl

def opff25c8750000 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+30152)}

theorem opff25c8750000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+30152)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30152})), 6⟩ s = opff25c8750000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opff25c8750000,h0,h1]
  all_goals try rfl

def op4883ec28 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-40}, flags := Flags.sub .q s.regs.rsp 40 s.flags, rip := s.rip+4}

theorem op4883ec28_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ s = op4883ec28 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4883ec28,h0]
  all_goals try rfl

def op741b (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+(27)) else {s with rip := s.rip+2}

theorem op741b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 27, 2⟩ s = op741b s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op741b,h0]
  all_goals try rfl

def op488b0b (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q s.regs.rbx}, rip := s.rip+3}

theorem op488b0b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx}), 3⟩ s = op488b0b s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op488b0b,h0]
  all_goals try rfl

def ope80c0b0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+2828}

theorem ope80c0b0000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+2828) = true) :
    step ⟨.call (.rel 2828), 5⟩ s = ope80c0b0000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope80c0b0000,h0,h1]
  all_goals try rfl

def ope8140b0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+2836}

theorem ope8140b0000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+2836) = true) :
    step ⟨.call (.rel 2836), 5⟩ s = ope8140b0000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope8140b0000,h0,h1]
  all_goals try rfl

def op89430c (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rbx+12) (Value.trunc .d s.regs.rax), rip := s.rip+3}

theorem op89430c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.mem {base := some .rbx, disp := 12}) (.reg .rax), 3⟩ s = op89430c s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op89430c,h0]
  all_goals try rfl

def op75e5 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+(-27)) else {s with rip := s.rip+2}

theorem op75e5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne (-27), 2⟩ s = op75e5 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op75e5,h0]
  all_goals try rfl

def op4883c428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+40}, flags := Flags.add .q s.regs.rsp 40 s.flags, rip := s.rip+4}

theorem op4883c428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s = op4883c428 s := by
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4883c428,h0]
  all_goals try rfl

def opff252a150000 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+5418)}

theorem opff252a150000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+5418)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5418})), 6⟩ s = opff252a150000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opff252a150000,h0,h1]
  all_goals try rfl

def opff25f2140000 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+5362)}

theorem opff25f2140000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+5362)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5362})), 6⟩ s = opff25f2140000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opff25f2140000,h0,h1]
  all_goals try rfl

end Quic.ShellClose.X86_64
