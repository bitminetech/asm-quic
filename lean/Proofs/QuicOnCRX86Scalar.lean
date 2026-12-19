import Proofs.QuicV3X86_64Width
import Proofs.QuicOnCRX86Decode

namespace Quic.OnCR.X86_64
open Quic.Baseline
open X86

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

open Quic.V3.X86_64 (shifted shiftStep)

def op53 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.rbx), rip := s.rip+1}

theorem op53_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.push .q (.reg .rbx), 1⟩ s = op53 s := by
  evaluateScalar op53
  all_goals try rfl

def op55 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.rbp), rip := s.rip+1}

theorem op55_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.push .q (.reg .rbp), 1⟩ s = op55 s := by
  evaluateScalar op55
  all_goals try rfl

def op4c8b4e08 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.mem.readSize .q (s.regs.rsi+8)}, rip := s.rip+4}

theorem op4c8b4e08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩ s = op4c8b4e08 s := by
  evaluateScalar op4c8b4e08
  all_goals try rfl

def op488b36 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rsi+0)}, rip := s.rip+3}

theorem op488b36_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ s = op488b36 s := by
  evaluateScalar op488b36
  all_goals try rfl

def op4c39ce (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rsi s.regs.r9 s.flags, rip := s.rip+3}

theorem op4c39ce_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rsi) (.reg .r9), 3⟩ s = op4c39ce s := by
  evaluateScalar op4c39ce
  all_goals try rfl

def op0f83b0010000 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+432) else {s with rip := s.rip+6}

theorem op0f83b0010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 432, 6⟩ s = op0f83b0010000 s := by
  evaluateScalar op0f83b0010000
  all_goals try rfl

def op4c0fb61c37 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.rsi))}, rip := s.rip+5}

theorem op4c0fb61c37_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rsi}), 5⟩ s = op4c0fb61c37 s := by
  evaluateScalar op4c0fb61c37
  all_goals try rfl

def op48c7c06d010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 365}, rip := s.rip+7}

theorem op48c7c06d010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm 365), 7⟩ s = op48c7c06d010000 s := by
  evaluateScalar op48c7c06d010000
  all_goals try rfl

def op4983fb00 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r11 0 s.flags, rip := s.rip+4}

theorem op4983fb00_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r11) (.imm 0), 4⟩ s = op4983fb00 s := by
  evaluateScalar op4983fb00
  all_goals try rfl

def op7407 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+7) else {s with rip := s.rip+2}

theorem op7407_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 7, 2⟩ s = op7407 s := by
  evaluateScalar op7407
  all_goals try rfl

def op48c7c02f010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 303}, rip := s.rip+7}

theorem op48c7c02f010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm 303), 7⟩ s = op48c7c02f010000 s := by
  evaluateScalar op48c7c02f010000
  all_goals try rfl

def op4c01de (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+s.regs.r11}, flags := Flags.add .q s.regs.rsi s.regs.r11 s.flags, rip := s.rip+3}

theorem op4c01de_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsi) (.reg .r11), 3⟩ s = op4c01de s := by
  evaluateScalar op4c01de
  all_goals try rfl

def op4883c601 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+1}, flags := Flags.add .q s.regs.rsi 1 s.flags, rip := s.rip+4}

theorem op4883c601_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsi) (.imm 1), 4⟩ s = op4883c601 s := by
  evaluateScalar op4883c601
  all_goals try rfl

def op4989f0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsi}, rip := s.rip+3}

theorem op4989f0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩ s = op4989f0 s := by
  evaluateScalar op4989f0
  all_goals try rfl

def op4983c002 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.r8+2}, flags := Flags.add .q s.regs.r8 2 s.flags, rip := s.rip+4}

theorem op4983c002_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r8) (.imm 2), 4⟩ s = op4983c002 s := by
  evaluateScalar op4983c002
  all_goals try rfl

def op4d39c8 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 s.regs.r9 s.flags, rip := s.rip+3}

theorem op4d39c8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩ s = op4d39c8 s := by
  evaluateScalar op4d39c8
  all_goals try rfl

def op0f8780010000 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+384) else {s with rip := s.rip+6}

theorem op0f8780010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 384, 6⟩ s = op0f8780010000 s := by
  evaluateScalar op0f8780010000
  all_goals try rfl

def op4c0fb61437 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.rsi))}, rip := s.rip+5}

theorem op4c0fb61437_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .r10 (.mem {base := some .rdi, index := some .rsi}), 5⟩ s = op4c0fb61437 s := by
  evaluateScalar op4c0fb61437
  all_goals try rfl

def op49c1e208 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with r10 := s.regs.r10 <<< 8}, flags := Flags.shiftFlags .shl .q s.regs.r10 (s.regs.r10 <<< 8) 8 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op49c1e208_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shl .q (.reg .r10) (.imm8 8), 4⟩ s = op49c1e208 s := by
  evaluateScalar op49c1e208
  all_goals try rfl

def op480fb65c3701 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.rsi+1))}, rip := s.rip+6}

theorem op480fb65c3701_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 1}), 6⟩ s = op480fb65c3701 s := by
  evaluateScalar op480fb65c3701
  all_goals try rfl

def op4901da (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.r10+s.regs.rbx}, flags := Flags.add .q s.regs.r10 s.regs.rbx s.flags, rip := s.rip+3}

theorem op4901da_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r10) (.reg .rbx), 3⟩ s = op4901da s := by
  evaluateScalar op4901da
  all_goals try rfl

def op4d01c2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.r10+s.regs.r8}, flags := Flags.add .q s.regs.r10 s.regs.r8 s.flags, rip := s.rip+3}

theorem op4d01c2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r10) (.reg .r8), 3⟩ s = op4d01c2 s := by
  evaluateScalar op4d01c2
  all_goals try rfl

def op4d39ca (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r10 s.regs.r9 s.flags, rip := s.rip+3}

theorem op4d39ca_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩ s = op4d39ca s := by
  evaluateScalar op4d39ca
  all_goals try rfl

def op0f8762010000 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+354) else {s with rip := s.rip+6}

theorem op0f8762010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 354, 6⟩ s = op0f8762010000 s := by
  evaluateScalar op0f8762010000
  all_goals try rfl

def op48c7c001000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 1}, rip := s.rip+7}

theorem op48c7c001000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm 1), 7⟩ s = op48c7c001000000 s := by
  evaluateScalar op48c7c001000000
  all_goals try rfl

def op4d89d1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.r10}, rip := s.rip+3}

theorem op4d89d1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r9) (.reg .r10), 3⟩ s = op4d89d1 s := by
  evaluateScalar op4d89d1
  all_goals try rfl

def op4c89c6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r8}, rip := s.rip+3}

theorem op4c89c6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.reg .r8), 3⟩ s = op4c89c6 s := by
  evaluateScalar op4c89c6
  all_goals try rfl

def op0f8441010000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+321) else {s with rip := s.rip+6}

theorem op0f8441010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 321, 6⟩ s = op0f8441010000 s := by
  evaluateScalar op0f8441010000
  all_goals try rfl

def op4989f2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.rsi}, rip := s.rip+3}

theorem op4989f2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r10) (.reg .rsi), 3⟩ s = op4989f2 s := by
  evaluateScalar op4989f2
  all_goals try rfl

def op4983c204 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.r10+4}, flags := Flags.add .q s.regs.r10 4 s.flags, rip := s.rip+4}

theorem op4983c204_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r10) (.imm 4), 4⟩ s = op4983c204 s := by
  evaluateScalar op4983c204
  all_goals try rfl

def op0f8737010000 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+311) else {s with rip := s.rip+6}

theorem op0f8737010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 311, 6⟩ s = op0f8737010000 s := by
  evaluateScalar op0f8737010000
  all_goals try rfl

def op480fb60c37 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.rsi))}, rip := s.rip+5}

theorem op480fb60c37_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .rcx (.mem {base := some .rdi, index := some .rsi}), 5⟩ s = op480fb60c37 s := by
  evaluateScalar op480fb60c37
  all_goals try rfl

def op48c1e108 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx <<< 8}, flags := Flags.shiftFlags .shl .q s.regs.rcx (s.regs.rcx <<< 8) 8 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op48c1e108_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rcx) (.imm8 8), 4⟩ s = op48c1e108 s := by
  evaluateScalar op48c1e108
  all_goals try rfl

def op4801d9 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+s.regs.rbx}, flags := Flags.add .q s.regs.rcx s.regs.rbx s.flags, rip := s.rip+3}

theorem op4801d9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩ s = op4801d9 s := by
  evaluateScalar op4801d9
  all_goals try rfl

def op4c0fb65c3702 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.rsi+2))}, rip := s.rip+6}

theorem op4c0fb65c3702_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rsi, disp := 2}), 6⟩ s = op4c0fb65c3702 s := by
  evaluateScalar op4c0fb65c3702
  all_goals try rfl

def op49c1e308 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with r11 := s.regs.r11 <<< 8}, flags := Flags.shiftFlags .shl .q s.regs.r11 (s.regs.r11 <<< 8) 8 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op49c1e308_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shl .q (.reg .r11) (.imm8 8), 4⟩ s = op49c1e308 s := by
  evaluateScalar op49c1e308
  all_goals try rfl

def op480fb65c3703 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.rsi+3))}, rip := s.rip+6}

theorem op480fb65c3703_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 3}), 6⟩ s = op480fb65c3703 s := by
  evaluateScalar op480fb65c3703
  all_goals try rfl

def op4901db (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := s.regs.r11+s.regs.rbx}, flags := Flags.add .q s.regs.r11 s.regs.rbx s.flags, rip := s.rip+3}

theorem op4901db_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩ s = op4901db s := by
  evaluateScalar op4901db
  all_goals try rfl

def op4d01da (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.r10+s.regs.r11}, flags := Flags.add .q s.regs.r10 s.regs.r11 s.flags, rip := s.rip+3}

theorem op4d01da_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r10) (.reg .r11), 3⟩ s = op4d01da s := by
  evaluateScalar op4d01da
  all_goals try rfl

def op0f8706010000 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+262) else {s with rip := s.rip+6}

theorem op0f8706010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 262, 6⟩ s = op0f8706010000 s := by
  evaluateScalar op0f8706010000
  all_goals try rfl

def op483d2f010000 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 303 s.flags, rip := s.rip+6}

theorem op483d2f010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.imm 303), 6⟩ s = op483d2f010000 s := by
  evaluateScalar op483d2f010000
  all_goals try rfl

def op0f84ec000000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+236) else {s with rip := s.rip+6}

theorem op0f84ec000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 236, 6⟩ s = op0f84ec000000 s := by
  evaluateScalar op0f84ec000000
  all_goals try rfl

def op4c89c5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.r8}, rip := s.rip+3}

theorem op4c89c5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.reg .r8), 3⟩ s = op4c89c5 s := by
  evaluateScalar op4c89c5
  all_goals try rfl

def op4839f5 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp s.regs.rsi s.flags, rip := s.rip+3}

theorem op4839f5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rbp) (.reg .rsi), 3⟩ s = op4839f5 s := by
  evaluateScalar op4839f5
  all_goals try rfl

def op7437 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+55) else {s with rip := s.rip+2}

theorem op7437_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 55, 2⟩ s = op7437 s := by
  evaluateScalar op7437
  all_goals try rfl

def op4c0fb61c2f (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.rbp))}, rip := s.rip+5}

theorem op4c0fb61c2f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rbp}), 5⟩ s = op4c0fb61c2f s := by
  evaluateScalar op4c0fb61c2f
  all_goals try rfl

def op480fb65c2f01 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.rbp+1))}, rip := s.rip+6}

theorem op480fb65c2f01_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rbp, disp := 1}), 6⟩ s = op480fb65c2f01 s := by
  evaluateScalar op480fb65c2f01
  all_goals try rfl

def op4939cb (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r11 s.regs.rcx s.flags, rip := s.rip+3}

theorem op4939cb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r11) (.reg .rcx), 3⟩ s = op4939cb s := by
  evaluateScalar op4939cb
  all_goals try rfl

def op0f84c2000000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+194) else {s with rip := s.rip+6}

theorem op0f84c2000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 194, 6⟩ s = op0f84c2000000 s := by
  evaluateScalar op0f84c2000000
  all_goals try rfl

def op4c0fb65c2f02 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.rbp+2))}, rip := s.rip+6}

theorem op4c0fb65c2f02_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rbp, disp := 2}), 6⟩ s = op4c0fb65c2f02 s := by
  evaluateScalar op4c0fb65c2f02
  all_goals try rfl

def op480fb65c2f03 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.rbp+3))}, rip := s.rip+6}

theorem op480fb65c2f03_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rbp, disp := 3}), 6⟩ s = op480fb65c2f03 s := by
  evaluateScalar op480fb65c2f03
  all_goals try rfl

def op4c01dd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+s.regs.r11}, flags := Flags.add .q s.regs.rbp s.regs.r11 s.flags, rip := s.rip+3}

theorem op4c01dd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.reg .r11), 3⟩ s = op4c01dd s := by
  evaluateScalar op4c01dd
  all_goals try rfl

def op4883c504 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+4}, flags := Flags.add .q s.regs.rbp 4 s.flags, rip := s.rip+4}

theorem op4883c504_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.imm 4), 4⟩ s = op4883c504 s := by
  evaluateScalar op4883c504
  all_goals try rfl

def opebc4 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(-60)}

theorem opebc4_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(-60)) = true) :
    step ⟨.jmp (.rel (-60)), 2⟩ s = opebc4 s := by
  evaluateScalar opebc4
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4883f801 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 1 s.flags, rip := s.rip+4}

theorem op4883f801_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ s = op4883f801 s := by
  evaluateScalar op4883f801
  all_goals try rfl

def op0f84a3000000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+163) else {s with rip := s.rip+6}

theorem op0f84a3000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 163, 6⟩ s = op0f84a3000000 s := by
  evaluateScalar op0f84a3000000
  all_goals try rfl

def op4883f90d (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 13 s.flags, rip := s.rip+4}

theorem op4883f90d_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.imm 13), 4⟩ s = op4883f90d s := by
  evaluateScalar op4883f90d
  all_goals try rfl

def op7422 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+34) else {s with rip := s.rip+2}

theorem op7422_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 34, 2⟩ s = op7422 s := by
  evaluateScalar op7422
  all_goals try rfl

def op4883f939 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 57 s.flags, rip := s.rip+4}

theorem op4883f939_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.imm 57), 4⟩ s = op4883f939 s := by
  evaluateScalar op4883f939
  all_goals try rfl

def op0f8793000000 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+147) else {s with rip := s.rip+6}

theorem op0f8793000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 147, 6⟩ s = op0f8793000000 s := by
  evaluateScalar op0f8793000000
  all_goals try rfl

def op49bb03c43900003e0a02 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := 146998107567670275}, rip := s.rip+10}

theorem op49bb03c43900003e0a02_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r11) (.imm 146998107567670275), 10⟩ s = op49bb03c43900003e0a02 s := by
  evaluateScalar op49bb03c43900003e0a02
  all_goals try rfl

def op49d3eb (s : Cpu) : Cpu :=
  shifted s .shr .q .r11 (Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8)) 3

theorem op49d3eb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shr .q (.reg .r11) .cl, 3⟩ s = op49d3eb s := by
  exact shiftStep s h0 .shr .q .r11 .cl 3

def op49f7c301000000 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.r11 &&& 1) s.undefBit.1 s.flags,rip := s.rip+7}

theorem op49f7c301000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .r11) (.imm 1), 7⟩ s = op49f7c301000000 s := by
  evaluateScalar op49f7c301000000
  all_goals try rfl

def op7576 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+118) else {s with rip := s.rip+2}

theorem op7576_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 118, 2⟩ s = op7576 s := by
  evaluateScalar op7576
  all_goals try rfl

def opeb7b (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(123)}

theorem opeb7b_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(123)) = true) :
    step ⟨.jmp (.rel 123), 2⟩ s = opeb7b s := by
  evaluateScalar opeb7b
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48c7c032010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 306}, rip := s.rip+7}

theorem op48c7c032010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm 306), 7⟩ s = op48c7c032010000 s := by
  evaluateScalar op48c7c032010000
  all_goals try rfl

def op4889f5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rsi}, rip := s.rip+3}

theorem op4889f5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ s = op4889f5 s := by
  evaluateScalar op4889f5
  all_goals try rfl

def op4883c508 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+8}, flags := Flags.add .q s.regs.rbp 8 s.flags, rip := s.rip+4}

theorem op4883c508_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.imm 8), 4⟩ s = op4883c508 s := by
  evaluateScalar op4883c508
  all_goals try rfl

def op4c39d5 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp s.regs.r10 s.flags, rip := s.rip+3}

theorem op4c39d5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rbp) (.reg .r10), 3⟩ s = op4c39d5 s := by
  evaluateScalar op4c39d5
  all_goals try rfl

def op7768 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+2+104) else {s with rip := s.rip+2}

theorem op7768_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 104, 2⟩ s = op7768 s := by
  evaluateScalar op7768
  all_goals try rfl

def op4c0fb65c3704 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.rsi+4))}, rip := s.rip+6}

theorem op4c0fb65c3704_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rsi, disp := 4}), 6⟩ s = op4c0fb65c3704 s := by
  evaluateScalar op4c0fb65c3704
  all_goals try rfl

def op480fb65c3705 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.rsi+5))}, rip := s.rip+6}

theorem op480fb65c3705_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 5}), 6⟩ s = op480fb65c3705 s := by
  evaluateScalar op480fb65c3705
  all_goals try rfl

def op754c (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+76) else {s with rip := s.rip+2}

theorem op754c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 76, 2⟩ s = op754c s := by
  evaluateScalar op754c
  all_goals try rfl

def op4883c506 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+6}, flags := Flags.add .q s.regs.rbp 6 s.flags, rip := s.rip+4}

theorem op4883c506_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.imm 6), 4⟩ s = op4883c506 s := by
  evaluateScalar op4883c506
  all_goals try rfl

def op4901eb (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := s.regs.r11+s.regs.rbp}, flags := Flags.add .q s.regs.r11 s.regs.rbp s.flags, rip := s.rip+3}

theorem op4901eb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r11) (.reg .rbp), 3⟩ s = op4901eb s := by
  evaluateScalar op4901eb
  all_goals try rfl

def op4d39d3 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r11 s.regs.r10 s.flags, rip := s.rip+3}

theorem op4d39d3_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩ s = op4d39d3 s := by
  evaluateScalar op4d39d3
  all_goals try rfl

def op753d (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+61) else {s with rip := s.rip+2}

theorem op753d_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 61, 2⟩ s = op753d s := by
  evaluateScalar op753d
  all_goals try rfl

def op48c7c028010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 296}, rip := s.rip+7}

theorem op48c7c028010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm 296), 7⟩ s = op48c7c028010000 s := by
  evaluateScalar op48c7c028010000
  all_goals try rfl

def op4981fb03040000 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r11 1027 s.flags, rip := s.rip+7}

theorem op4981fb03040000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r11) (.imm 1027), 7⟩ s = op4981fb03040000 s := by
  evaluateScalar op4981fb03040000
  all_goals try rfl

def op740b (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+11) else {s with rip := s.rip+2}

theorem op740b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 11, 2⟩ s = op740b s := by
  evaluateScalar op740b
  all_goals try rfl

def op4883c502 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+2}, flags := Flags.add .q s.regs.rbp 2 s.flags, rip := s.rip+4}

theorem op4883c502_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.imm 2), 4⟩ s = op4883c502 s := by
  evaluateScalar op4883c502
  all_goals try rfl

def op75dc (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+(-36)) else {s with rip := s.rip+2}

theorem op75dc_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne (-36), 2⟩ s = op75dc s := by
  evaluateScalar op75dc
  all_goals try rfl

def opeb10 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(16)}

theorem opeb10_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(16)) = true) :
    step ⟨.jmp (.rel 16), 2⟩ s = opeb10 s := by
  evaluateScalar opeb10
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48c7c000000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 0}, rip := s.rip+7}

theorem op48c7c000000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ s = op48c7c000000000 s := by
  evaluateScalar op48c7c000000000
  all_goals try rfl

def opeb07 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(7)}

theorem opeb07_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(7)) = true) :
    step ⟨.jmp (.rel 7), 2⟩ s = opeb07 s := by
  evaluateScalar opeb07
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4c89d6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r10}, rip := s.rip+3}

theorem op4c89d6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.reg .r10), 3⟩ s = op4c89d6 s := by
  evaluateScalar op4c89d6
  all_goals try rfl

def ope9b6feffff (s : Cpu) : Cpu :=
  {s with rip := s.rip+5+(-330)}

theorem ope9b6feffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-330)) = true) :
    step ⟨.jmp (.rel (-330)), 5⟩ s = ope9b6feffff s := by
  evaluateScalar ope9b6feffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op7507 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+7) else {s with rip := s.rip+2}

theorem op7507_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 7, 2⟩ s = op7507 s := by
  evaluateScalar op7507
  all_goals try rfl

def op488902 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdx+0) s.regs.rax, rip := s.rip+3}

theorem op488902_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ s = op488902 s := by
  evaluateScalar op488902
  all_goals try rfl

def op5d (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, rbp := s.mem.readSize .q s.regs.rsp}, rip := s.rip+1}

theorem op5d_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.pop .q (.reg .rbp), 1⟩ s = op5d s := by
  evaluateScalar op5d
  all_goals try rfl

def op5b (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, rbx := s.mem.readSize .q s.regs.rsp}, rip := s.rip+1}

theorem op5b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.pop .q (.reg .rbx), 1⟩ s = op5b s := by
  evaluateScalar op5b
  all_goals try rfl

def opc3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8}, rip := s.mem.readSize .q s.regs.rsp}

theorem opc3_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s = opc3 s := by
  evaluateScalar opc3
  all_goals try rfl


end Quic.OnCR.X86_64
