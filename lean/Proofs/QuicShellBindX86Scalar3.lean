import Expected.QuicShellBindX86Engine

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.Baseline
open X86

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

def op4c89e9 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r13}, rip := s.rip+3}

theorem op4c89e9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ s = op4c89e9 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4c89e9,h0]
  all_goals try rfl

def opba7e660480 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 2147772030}, rip := s.rip+5}

theorem opba7e660480_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rdx) (.imm 2147772030), 5⟩ s = opba7e660480 s := by
  have move (x : Val) : step ⟨.mov .d (.reg .rdx) (.imm x),5⟩ s =
      {s with regs := {s.regs with rdx := x &&& 4294967295#64},rip := s.rip+5} := by
    simp [step,Cpu.stopped,h0,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,
      Value.trunc,Value.zext,Value.writeView,Size.mask,BitVec.and_assoc]
  rw [move]
  have small : (2147772030 : Val) &&& 4294967295#64 = (2147772030 : Val) := by decide
  rw [small]
  rfl

def op4c8d442454 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp + 84}, rip := s.rip+5}

theorem op4c8d442454_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .r8 {base := some .rsp, disp := 84}, 5⟩ s = op4c8d442454 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4c8d442454,h0]
  all_goals try rfl

def ope8d80e0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(3800)}

theorem ope8d80e0000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(3800)) = true) :
    step ⟨.call (.rel 3800), 5⟩ s = ope8d80e0000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope8d80e0000,h0,h1]
  all_goals try rfl

def op0f851f010000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+287) else {s with rip := s.rip+6}

theorem op0f851f010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 287, 6⟩ s = op0f851f010000 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op0f851f010000,h0]
  all_goals try rfl

def op4c896c2430 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.r13, rip := s.rip+5}

theorem op4c896c2430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r13), 5⟩ s = op4c896c2430 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4c896c2430,h0]
  all_goals try rfl

def op488d7c2430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp + 48}, rip := s.rip+5}

theorem op488d7c2430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ s = op488d7c2430 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op488d7c2430,h0]
  all_goals try rfl

def op488d742438 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 56}, rip := s.rip+5}

theorem op488d742438_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩ s = op488d742438 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op488d742438,h0]
  all_goals try rfl

def ope8bcfdffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-580)}

theorem ope8bcfdffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-580)) = true) :
    step ⟨.call (.rel (-580)), 5⟩ s = ope8bcfdffff s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope8bcfdffff,h0,h1]
  all_goals try rfl

def op7531 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+49) else {s with rip := s.rip+2}

theorem op7531_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 49, 2⟩ s = op7531 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op7531,h0]
  all_goals try rfl

def opba29000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 41}, rip := s.rip+5}

theorem opba29000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rdx) (.imm 41), 5⟩ s = opba29000000 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opba29000000,h0]
  all_goals try rfl

def op41b81b000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := 27}, rip := s.rip+6}

theorem op41b81b000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .r8) (.imm 27), 6⟩ s = op41b81b000000 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op41b81b000000,h0]
  all_goals try rfl

def op4c8d4c2454 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.rsp + 84}, rip := s.rip+5}

theorem op4c8d4c2454_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .r9 {base := some .rsp, disp := 84}, 5⟩ s = op4c8d4c2454 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4c8d4c2454,h0]
  all_goals try rfl

def op48c744242004000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) 4, rip := s.rip+9}

theorem op48c744242004000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 4), 9⟩ s = op48c744242004000000 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op48c744242004000000,h0]
  all_goals try rfl

def ope89c0e0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(3740)}

theorem ope89c0e0000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(3740)) = true) :
    step ⟨.call (.rel 3740), 5⟩ s = ope89c0e0000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope89c0e0000,h0,h1]
  all_goals try rfl

def op0f85d3000000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+211) else {s with rip := s.rip+6}

theorem op0f85d3000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 211, 6⟩ s = op0f85d3000000 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op0f85d3000000,h0]
  all_goals try rfl

def opc744245400004000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rsp+84) 4194304, rip := s.rip+8}

theorem opc744245400004000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.mem {base := some .rsp, disp := 84}) (.imm 4194304), 8⟩ s = opc744245400004000 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opc744245400004000,h0]
  all_goals try rfl

def opbaffff0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 65535}, rip := s.rip+5}

theorem opbaffff0000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rdx) (.imm 65535), 5⟩ s = opbaffff0000 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opbaffff0000,h0]
  all_goals try rfl

def op41b802100000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := 4098}, rip := s.rip+6}

theorem op41b802100000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .r8) (.imm 4098), 6⟩ s = op41b802100000 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op41b802100000,h0]
  all_goals try rfl

def ope86b0e0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(3691)}

theorem ope86b0e0000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(3691)) = true) :
    step ⟨.call (.rel 3691), 5⟩ s = ope86b0e0000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope86b0e0000,h0,h1]
  all_goals try rfl

def op41b801100000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := 4097}, rip := s.rip+6}

theorem op41b801100000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .r8) (.imm 4097), 6⟩ s = op41b801100000 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op41b801100000,h0]
  all_goals try rfl

def ope84a0e0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(3658)}

theorem ope84a0e0000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(3658)) = true) :
    step ⟨.call (.rel 3658), 5⟩ s = ope84a0e0000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope84a0e0000,h0,h1]
  all_goals try rfl

def op488d742430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 48}, rip := s.rip+5}

theorem op488d742430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ s = op488d742430 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op488d742430,h0]
  all_goals try rfl

def op488d542450 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 80}, rip := s.rip+5}

theorem op488d542450_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩ s = op488d542450 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op488d542450,h0]
  all_goals try rfl

def ope888fdffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-632)}

theorem ope888fdffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-632)) = true) :
    step ⟨.call (.rel (-632)), 5⟩ s = ope888fdffff s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope888fdffff,h0,h1]
  all_goals try rfl

def op488d542430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 48}, rip := s.rip+5}

theorem op488d542430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ s = op488d542430 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op488d542430,h0]
  all_goals try rfl

def op448b442450 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := Value.trunc .d (s.mem.readSize .d (s.regs.rsp+80))}, rip := s.rip+5}

theorem op448b442450_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩ s = op448b442450 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op448b442450,h0]
  all_goals try rfl

def ope8360e0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(3638)}

theorem ope8360e0000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(3638)) = true) :
    step ⟨.call (.rel 3638), 5⟩ s = ope8360e0000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope8360e0000,h0,h1]
  all_goals try rfl

def op7561 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+97) else {s with rip := s.rip+2}

theorem op7561_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 97, 2⟩ s = op7561 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op7561,h0]
  all_goals try rfl

def opc744245020000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rsp+80) 32, rip := s.rip+8}

theorem opc744245020000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.mem {base := some .rsp, disp := 80}) (.imm 32), 8⟩ s = opc744245020000000 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opc744245020000000,h0]
  all_goals try rfl

def op4c8d442450 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp + 80}, rip := s.rip+5}

theorem op4c8d442450_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .r8 {base := some .rsp, disp := 80}, 5⟩ s = op4c8d442450 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4c8d442450,h0]
  all_goals try rfl

def ope8280e0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(3624)}

theorem ope8280e0000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(3624)) = true) :
    step ⟨.call (.rel 3624), 5⟩ s = ope8280e0000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope8280e0000,h0,h1]
  all_goals try rfl

def op7543 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+67) else {s with rip := s.rip+2}

theorem op7543_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 67, 2⟩ s = op7543 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op7543,h0]
  all_goals try rfl

def ope896fdffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-618)}

theorem ope896fdffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-618)) = true) :
    step ⟨.call (.rel (-618)), 5⟩ s = ope896fdffff s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope896fdffff,h0,h1]
  all_goals try rfl

def ope878fdffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-648)}

theorem ope878fdffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-648)) = true) :
    step ⟨.call (.rel (-648)), 5⟩ s = ope878fdffff s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope878fdffff,h0,h1]
  all_goals try rfl

def opeb21 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(33)}

theorem opeb21_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(33)) = true) :
    step ⟨.jmp (.rel 33), 2⟩ s = opeb21 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opeb21,h0,h1]
  all_goals try rfl

def ope8e40d0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(3556)}

theorem ope8e40d0000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(3556)) = true) :
    step ⟨.call (.rel 3556), 5⟩ s = ope8e40d0000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope8e40d0000,h0,h1]
  all_goals try rfl

def ope8ea0d0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(3562)}

theorem ope8ea0d0000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(3562)) = true) :
    step ⟨.call (.rel 3562), 5⟩ s = ope8ea0d0000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, ope8ea0d0000,h0,h1]
  all_goals try rfl

def op4189442418 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.r12+24) (Value.trunc .d s.regs.rax), rip := s.rip+5}

theorem op4189442418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩ s = op4189442418 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4189442418,h0]
  all_goals try rfl

def op4883c458 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+88}, flags := Flags.add .q s.regs.rsp 88 s.flags, rip := s.rip+4}

theorem op4883c458_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ s = op4883c458 s := by
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, op4883c458,h0]
  all_goals try rfl

def opff25aa150000 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+5546)}

theorem opff25aa150000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+5546)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5546})), 6⟩ s = opff25aa150000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opff25aa150000,h0,h1]
  all_goals try rfl

def opff2582150000 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+5506)}

theorem opff2582150000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+5506)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5506})), 6⟩ s = opff2582150000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opff2582150000,h0,h1]
  all_goals try rfl

def opff2542150000 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+5442)}

theorem opff2542150000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+5442)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5442})), 6⟩ s = opff2542150000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opff2542150000,h0,h1]
  all_goals try rfl

def opff252a150000 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+5418)}

theorem opff252a150000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+5418)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5418})), 6⟩ s = opff252a150000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opff252a150000,h0,h1]
  all_goals try rfl

def opff25f2140000 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+5362)}

theorem opff25f2140000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+5362)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5362})), 6⟩ s = opff25f2140000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opff25f2140000,h0,h1]
  all_goals try rfl

def opff257a150000 (s : Cpu) : Cpu :=
  {s with rip := s.mem.readSize .q (s.rip+6+5498)}

theorem opff257a150000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q (s.rip+6+5498)) = true) :
    step ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5498})), 6⟩ s = opff257a150000 s := by
  try simp at h1
  simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, opff257a150000,h0,h1]
  all_goals try rfl

end Quic.ShellUDP.Bind.X86_64.BindProof
