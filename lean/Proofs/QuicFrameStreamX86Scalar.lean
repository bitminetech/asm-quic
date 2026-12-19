import Proofs.QuicV3X86_64Width
import Proofs.QuicFrameStreamX86Decode

namespace Quic.FrameStream.X86_64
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

def op4154 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.r12), rip := s.rip+2}

theorem op4154_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.push .q (.reg .r12), 2⟩ s = op4154 s := by
  evaluateScalar op4154
  all_goals try rfl

def op4155 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.r13), rip := s.rip+2}

theorem op4155_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.push .q (.reg .r13), 2⟩ s = op4155 s := by
  evaluateScalar op4155
  all_goals try rfl

def op4883ec58 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-88}, flags := Flags.sub .q s.regs.rsp 88 s.flags, rip := s.rip+4}

theorem op4883ec58_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ s = op4883ec58 s := by
  evaluateScalar op4883ec58
  all_goals try rfl

def op4889fb (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rdi}, rip := s.rip+3}

theorem op4889fb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ s = op4889fb s := by
  evaluateScalar op4889fb
  all_goals try rfl

def op4889d5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rdx}, rip := s.rip+3}

theorem op4889d5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩ s = op4889d5 s := by
  evaluateScalar op4889d5
  all_goals try rfl

def op4989cc (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rcx}, rip := s.rip+3}

theorem op4989cc_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩ s = op4989cc s := by
  evaluateScalar op4989cc
  all_goals try rfl

def op488b06 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsi+0)}, rip := s.rip+3}

theorem op488b06_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ s = op488b06 s := by
  evaluateScalar op488b06
  all_goals try rfl

def op4c8b5608 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.mem.readSize .q (s.regs.rsi+8)}, rip := s.rip+4}

theorem op4c8b5608_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩ s = op4c8b5608 s := by
  evaluateScalar op4c8b5608
  all_goals try rfl

def op4c8b6e18 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rsi+24)}, rip := s.rip+4}

theorem op4c8b6e18_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 24}), 4⟩ s = op4c8b6e18 s := by
  evaluateScalar op4c8b6e18
  all_goals try rfl

def op488b7610 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rsi+16)}, rip := s.rip+4}

theorem op488b7610_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 16}), 4⟩ s = op488b7610 s := by
  evaluateScalar op488b7610
  all_goals try rfl

def op4889442420 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rax, rip := s.rip+5}

theorem op4889442420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ s = op4889442420 s := by
  evaluateScalar op4889442420
  all_goals try rfl

def op4889ef (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp}, rip := s.rip+3}

theorem op4889ef_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ s = op4889ef s := by
  evaluateScalar op4889ef
  all_goals try rfl

def op488d542428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 40}, rip := s.rip+5}

theorem op488d542428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ s = op488d542428 s := by
  evaluateScalar op488d542428
  all_goals try rfl

def op41bb08000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := 8}, rip := s.rip+6}

theorem op41bb08000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .r11) (.imm 8), 6⟩ s = op41bb08000000 s := by
  evaluateScalar op41bb08000000
  all_goals try rfl

def op4531c9 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r9 := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+3}

theorem op4531c9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ s = op4531c9 s := by
  evaluateScalar op4531c9
  all_goals try rfl

def op4d85dd (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.r13 &&& s.regs.r11) s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4d85dd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .r13) (.reg .r11), 3⟩ s = op4d85dd s := by
  evaluateScalar op4d85dd
  all_goals try rfl

def op744c (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+76) else {s with rip := s.rip+2}

theorem op744c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 76, 2⟩ s = op744c s := by
  evaluateScalar op744c
  all_goals try rfl

def op4939f2 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r10 s.regs.rsi s.flags, rip := s.rip+3}

theorem op4939f2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩ s = op4939f2 s := by
  evaluateScalar op4939f2
  all_goals try rfl

def op0f83ac000000 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+172) else {s with rip := s.rip+6}

theorem op0f83ac000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 172, 6⟩ s = op0f83ac000000 s := by
  evaluateScalar op0f83ac000000
  all_goals try rfl

def op420fb60c17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.r10))}, rip := s.rip+5}

theorem op420fb60c17_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩ s = op420fb60c17 s := by
  evaluateScalar op420fb60c17
  all_goals try rfl

def op4189c9 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := Value.trunc .d s.regs.rcx}, rip := s.rip+3}

theorem op4189c9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .r9) (.reg .rcx), 3⟩ s = op4189c9 s := by
  evaluateScalar op4189c9
  all_goals try rfl

def opc1e906 (s : Cpu) : Cpu :=
  shifted s .shr .d .rcx 6 3

theorem opc1e906_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩ s = opc1e906 s := by
  exact shiftStep s h0 .shr .d .rcx (.imm8 6) 3

def op41b801000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := 1}, rip := s.rip+6}

theorem op41b801000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .r8) (.imm 1), 6⟩ s = op41b801000000 s := by
  evaluateScalar op41b801000000
  all_goals try rfl

def op49d3e0 (s : Cpu) : Cpu :=
  shifted s .shl .q .r8 (Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8)) 3

theorem op49d3e0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shl .q (.reg .r8) .cl, 3⟩ s = op49d3e0 s := by
  exact shiftStep s h0 .shl .q .r8 .cl 3

def op4889f0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rsi}, rip := s.rip+3}

theorem op4889f0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ s = op4889f0 s := by
  evaluateScalar op4889f0
  all_goals try rfl

def op4c29d0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r10}, flags := Flags.sub .q s.regs.rax s.regs.r10 s.flags, rip := s.rip+3}

theorem op4c29d0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩ s = op4c29d0 s := by
  evaluateScalar op4c29d0
  all_goals try rfl

def op4c39c0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.r8 s.flags, rip := s.rip+3}

theorem op4c39c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ s = op4c39c0 s := by
  evaluateScalar op4c39c0
  all_goals try rfl

def op0f8289000000 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+137) else {s with rip := s.rip+6}

theorem op0f8289000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b 137, 6⟩ s = op0f8289000000 s := by
  evaluateScalar op0f8289000000
  all_goals try rfl

def op4d01d0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.r8+s.regs.r10}, flags := Flags.add .q s.regs.r8 s.regs.r10 s.flags, rip := s.rip+3}

theorem op4d01d0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩ s = op4d01d0 s := by
  evaluateScalar op4d01d0
  all_goals try rfl

def op4183e13f (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r9 := (Value.trunc .d (Value.trunc .d s.regs.r9 &&& 63#64))},flags := Flags.logic .d (Value.trunc .d (Value.trunc .d s.regs.r9 &&& 63#64)) s.undefBit.1 s.flags,rip := s.rip+4}

theorem op4183e13f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .and .d (.reg .r9) (.imm 63), 4⟩ s = op4183e13f s := by
  evaluateScalar op4183e13f
  all_goals try rfl

def op49ffc2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.r10+1},flags := Flags.inc .q s.regs.r10 s.flags,rip := s.rip+3}

theorem op49ffc2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.un .inc .q (.reg .r10), 3⟩ s = op49ffc2 s := by
  evaluateScalar op49ffc2
  all_goals try rfl

def op4d39c2 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r10 s.regs.r8 s.flags, rip := s.rip+3}

theorem op4d39c2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩ s = op4d39c2 s := by
  evaluateScalar op4d39c2
  all_goals try rfl

def op7311 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+17) else {s with rip := s.rip+2}

theorem op7311_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 17, 2⟩ s = op7311 s := by
  evaluateScalar op7311
  all_goals try rfl

def op49c1e108 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with r9 := s.regs.r9 <<< 8}, flags := Flags.shiftFlags .shl .q s.regs.r9 (s.regs.r9 <<< 8) 8 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op49c1e108_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shl .q (.reg .r9) (.imm8 8), 4⟩ s = op49c1e108 s := by
  evaluateScalar op49c1e108
  all_goals try rfl

def op4909c9 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r9 := (s.regs.r9 ||| s.regs.rcx)},flags := Flags.logic .q (s.regs.r9 ||| s.regs.rcx) s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4909c9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .or .q (.reg .r9) (.reg .rcx), 3⟩ s = op4909c9 s := by
  evaluateScalar op4909c9
  all_goals try rfl

def opebea (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(-22)}

theorem opebea_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(-22)) = true) :
    step ⟨.jmp (.rel (-22)), 2⟩ s = opebea s := by
  evaluateScalar opebea
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4c890a (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdx+0) s.regs.r9, rip := s.rip+3}

theorem op4c890a_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩ s = op4c890a s := by
  evaluateScalar op4c890a
  all_goals try rfl

def op4883c208 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rdx+8}, flags := Flags.add .q s.regs.rdx 8 s.flags, rip := s.rip+4}

theorem op4883c208_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩ s = op4883c208 s := by
  evaluateScalar op4883c208
  all_goals try rfl

def op49d1eb (s : Cpu) : Cpu :=
  shifted s .shr .q .r11 1 3

theorem op49d1eb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shr .q (.reg .r11) (.imm8 1), 3⟩ s = op49d1eb s := by
  exact shiftStep s h0 .shr .q .r11 (.imm8 1) 3

def op4983fb01 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r11 1 s.flags, rip := s.rip+4}

theorem op4983fb01_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r11) (.imm 1), 4⟩ s = op4983fb01 s := by
  evaluateScalar op4983fb01
  all_goals try rfl

def op759c (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+(-100)) else {s with rip := s.rip+2}

theorem op759c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne (-100), 2⟩ s = op759c s := by
  evaluateScalar op759c
  all_goals try rfl

def op4c29d6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi-s.regs.r10}, flags := Flags.sub .q s.regs.rsi s.regs.r10 s.flags, rip := s.rip+3}

theorem op4c29d6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsi) (.reg .r10), 3⟩ s = op4c29d6 s := by
  evaluateScalar op4c29d6
  all_goals try rfl

def op488b442438 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+56)}, rip := s.rip+5}

theorem op488b442438_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩ s = op488b442438 s := by
  evaluateScalar op488b442438
  all_goals try rfl

def op4839f0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.rsi s.flags, rip := s.rip+3}

theorem op4839f0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩ s = op4839f0 s := by
  evaluateScalar op4839f0
  all_goals try rfl

def op774c (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+2+76) else {s with rip := s.rip+2}

theorem op774c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 76, 2⟩ s = op774c s := by
  evaluateScalar op774c
  all_goals try rfl

def op41f6c502 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((Value.trunc .b s.regs.r13) &&& 2#64) s.undefBit.1 s.flags,rip := s.rip+4}

theorem op41f6c502_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .b (.reg .r13) (.imm 2), 4⟩ s = op41f6c502 s := by
  evaluateScalar op41f6c502
  all_goals try rfl

def op480f44c6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := if Cc.e.eval s.flags then s.regs.rsi else s.regs.rax}, rip := s.rip+4}

theorem op480f44c6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.cmov .e .q .rax (.reg .rsi), 4⟩ s = op480f44c6 s := by
  evaluateScalar op480f44c6
  all_goals try rfl

def op4889442438 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rax, rip := s.rip+5}

theorem op4889442438_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩ s = op4889442438 s := by
  evaluateScalar op4889442438
  all_goals try rfl

def op4c01d0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.r10}, flags := Flags.add .q s.regs.rax s.regs.r10 s.flags, rip := s.rip+3}

theorem op4c01d0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩ s = op4c01d0 s := by
  evaluateScalar op4c01d0
  all_goals try rfl

def op48890424 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+0) s.regs.rax, rip := s.rip+4}

theorem op48890424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ s = op48890424 s := by
  evaluateScalar op48890424
  all_goals try rfl

def op4c89d0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r10}, rip := s.rip+3}

theorem op4c89d0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩ s = op4c89d0 s := by
  evaluateScalar op4c89d0
  all_goals try rfl

def op83e007 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := (Value.trunc .d (Value.trunc .d s.regs.rax &&& 7#64))},flags := Flags.logic .d (Value.trunc .d (Value.trunc .d s.regs.rax &&& 7#64)) s.undefBit.1 s.flags,rip := s.rip+3}

theorem op83e007_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .and .d (.reg .rax) (.imm 7), 3⟩ s = op83e007 s := by
  evaluateScalar op83e007
  all_goals try rfl

def op4183e501 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r13 := (Value.trunc .d (Value.trunc .d s.regs.r13 &&& 1#64))},flags := Flags.logic .d (Value.trunc .d (Value.trunc .d s.regs.r13 &&& 1#64)) s.undefBit.1 s.flags,rip := s.rip+4}

theorem op4183e501_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .and .d (.reg .r13) (.imm 1), 4⟩ s = op4183e501 s := by
  evaluateScalar op4183e501
  all_goals try rfl

def op4889442440 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rax, rip := s.rip+5}

theorem op4889442440_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩ s = op4889442440 s := by
  evaluateScalar op4889442440
  all_goals try rfl

def op4c896c2448 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.r13, rip := s.rip+5}

theorem op4c896c2448_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r13), 5⟩ s = op4c896c2448 s := by
  evaluateScalar op4c896c2448
  all_goals try rfl

def op4983e2f8 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r10 := (s.regs.r10 &&& (-8#64))},flags := Flags.logic .q (s.regs.r10 &&& (-8#64)) s.undefBit.1 s.flags,rip := s.rip+4}

theorem op4983e2f8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .and .q (.reg .r10) (.imm (-8)), 4⟩ s = op4983e2f8 s := by
  evaluateScalar op4983e2f8
  all_goals try rfl

def op4889df (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx}, rip := s.rip+3}

theorem op4889df_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ s = op4889df s := by
  evaluateScalar op4889df
  all_goals try rfl

def op488d742420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 32}, rip := s.rip+5}

theorem op488d742420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ s = op488d742420 s := by
  evaluateScalar op488d742420
  all_goals try rfl

def op4a8d541500 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rbp + s.regs.r10}, rip := s.rip+5}

theorem op4a8d541500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rbp, index := some .r10}, 5⟩ s = op4a8d541500 s := by
  evaluateScalar op4a8d541500
  all_goals try rfl

def op4c89e1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r12}, rip := s.rip+3}

theorem op4c89e1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩ s = op4c89e1 s := by
  evaluateScalar op4c89e1
  all_goals try rfl

def ope839d3ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-11463)}

theorem ope839d3ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-11463)) = true) :
    step ⟨.call (.rel (-11463)), 5⟩ s = ope839d3ffff s := by
  evaluateScalar ope839d3ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b0c24 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+0)}, rip := s.rip+4}

theorem op488b0c24_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ s = op488b0c24 s := by
  evaluateScalar op488b0c24
  all_goals try rfl

def op49894c2408 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+8) s.regs.rcx, rip := s.rip+5}

theorem op49894c2408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rcx), 5⟩ s = op49894c2408 s := by
  evaluateScalar op49894c2408
  all_goals try rfl

def opeb05 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(5)}

theorem opeb05_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(5)) = true) :
    step ⟨.jmp (.rel 5), 2⟩ s = opeb05 s := by
  evaluateScalar opeb05
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opb802000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 2}, rip := s.rip+5}

theorem opb802000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ s = opb802000000 s := by
  evaluateScalar opb802000000
  all_goals try rfl

def op4883c458 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+88}, flags := Flags.add .q s.regs.rsp 88 s.flags, rip := s.rip+4}

theorem op4883c458_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ s = op4883c458 s := by
  evaluateScalar op4883c458
  all_goals try rfl

def op415d (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, r13 := s.mem.readSize .q s.regs.rsp}, rip := s.rip+2}

theorem op415d_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.pop .q (.reg .r13), 2⟩ s = op415d s := by
  evaluateScalar op415d
  all_goals try rfl

def op415c (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, r12 := s.mem.readSize .q s.regs.rsp}, rip := s.rip+2}

theorem op415c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.pop .q (.reg .r12), 2⟩ s = op415c s := by
  evaluateScalar op415c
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


end Quic.FrameStream.X86_64
