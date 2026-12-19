import Proofs.QuicV3X86_64Width
import Proofs.QuicFrameNewCidX86Decode

namespace Quic.FrameNewCid.X86_64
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

def op41bb10000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := 16}, rip := s.rip+6}

theorem op41bb10000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .r11) (.imm 16), 6⟩ s = op41bb10000000 s := by
  evaluateScalar op41bb10000000
  all_goals try rfl

def op4939f2 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r10 s.regs.rsi s.flags, rip := s.rip+3}

theorem op4939f2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩ s = op4939f2 s := by
  evaluateScalar op4939f2
  all_goals try rfl

def op0f8371020000 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+625) else {s with rip := s.rip+6}

theorem op0f8371020000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 625, 6⟩ s = op0f8371020000 s := by
  evaluateScalar op0f8371020000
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

def op0f824e020000 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+590) else {s with rip := s.rip+6}

theorem op0f824e020000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b 590, 6⟩ s = op0f824e020000 s := by
  evaluateScalar op0f824e020000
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

def op4983fb04 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r11 4 s.flags, rip := s.rip+4}

theorem op4983fb04_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r11) (.imm 4), 4⟩ s = op4983fb04 s := by
  evaluateScalar op4983fb04
  all_goals try rfl

def op75a4 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+(-92)) else {s with rip := s.rip+2}

theorem op75a4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne (-92), 2⟩ s = op75a4 s := by
  evaluateScalar op75a4
  all_goals try rfl

def op4c8b6c2428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5}

theorem op4c8b6c2428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩ s = op4c8b6c2428 s := by
  evaluateScalar op4c8b6c2428
  all_goals try rfl

def op488b7c2420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+32)}, rip := s.rip+5}

theorem op488b7c2420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩ s = op488b7c2420 s := by
  evaluateScalar op488b7c2420
  all_goals try rfl

def op4801fb (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rbx+s.regs.rdi}, flags := Flags.add .q s.regs.rbx s.regs.rdi s.flags, rip := s.rip+3}

theorem op4801fb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbx) (.reg .rdi), 3⟩ s = op4801fb s := by
  evaluateScalar op4801fb
  all_goals try rfl

def op4d39cd (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r13 s.regs.r9 s.flags, rip := s.rip+3}

theorem op4d39cd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r13) (.reg .r9), 3⟩ s = op4d39cd s := by
  evaluateScalar op4d39cd
  all_goals try rfl

def op0f8208020000 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+520) else {s with rip := s.rip+6}

theorem op0f8208020000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b 520, 6⟩ s = op0f8208020000 s := by
  evaluateScalar op0f8208020000
  all_goals try rfl

def op0f83ff010000 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+511) else {s with rip := s.rip+6}

theorem op0f83ff010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 511, 6⟩ s = op0f83ff010000 s := by
  evaluateScalar op0f83ff010000
  all_goals try rfl

def op420fb64c1500 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := Value.trunc .b (s.mem.readSize .b (s.regs.rbp + s.regs.r10))}, rip := s.rip+6}

theorem op420fb64c1500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .d .b .rcx (.mem {base := some .rbp, index := some .r10}), 6⟩ s = op420fb64c1500 s := by
  evaluateScalar op420fb64c1500
  all_goals try rfl

def op4885c9 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rcx s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885c9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ s = op4885c9 s := by
  evaluateScalar op4885c9
  all_goals try rfl

def op0f84ed010000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+493) else {s with rip := s.rip+6}

theorem op0f84ed010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 493, 6⟩ s = op0f84ed010000 s := by
  evaluateScalar op0f84ed010000
  all_goals try rfl

def op48c7c014000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 20}, rip := s.rip+7}

theorem op48c7c014000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm 20), 7⟩ s = op48c7c014000000 s := by
  evaluateScalar op48c7c014000000
  all_goals try rfl

def op4839c8 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.rcx s.flags, rip := s.rip+3}

theorem op4839c8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩ s = op4839c8 s := by
  evaluateScalar op4839c8
  all_goals try rfl

def op0f82dd010000 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+477) else {s with rip := s.rip+6}

theorem op0f82dd010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b 477, 6⟩ s = op0f82dd010000 s := by
  evaluateScalar op0f82dd010000
  all_goals try rfl

def op488d7110 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rcx + 16}, rip := s.rip+4}

theorem op488d7110_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rcx, disp := 16}, 4⟩ s = op488d7110 s := by
  evaluateScalar op488d7110
  all_goals try rfl

def op4839f0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.rsi s.flags, rip := s.rip+3}

theorem op4839f0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩ s = op4839f0 s := by
  evaluateScalar op4839f0
  all_goals try rfl

def op0f82ca010000 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+458) else {s with rip := s.rip+6}

theorem op0f82ca010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b 458, 6⟩ s = op0f82ca010000 s := by
  evaluateScalar op0f82ca010000
  all_goals try rfl

def op4c01d6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+s.regs.r10}, flags := Flags.add .q s.regs.rsi s.regs.r10 s.flags, rip := s.rip+3}

theorem op4c01d6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsi) (.reg .r10), 3⟩ s = op4c01d6 s := by
  evaluateScalar op4c01d6
  all_goals try rfl

def op4c01d5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+s.regs.r10}, flags := Flags.add .q s.regs.rbp s.regs.r10 s.flags, rip := s.rip+3}

theorem op4c01d5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.reg .r10), 3⟩ s = op4c01d5 s := by
  evaluateScalar op4c01d5
  all_goals try rfl

def op488b4368 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+104)}, rip := s.rip+4}

theorem op488b4368_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 104}), 4⟩ s = op488b4368 s := by
  evaluateScalar op488b4368
  all_goals try rfl

def op4885c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = op4885c0 s := by
  evaluateScalar op4885c0
  all_goals try rfl

def op0f8495010000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+405) else {s with rip := s.rip+6}

theorem op0f8495010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 405, 6⟩ s = op0f8495010000 s := by
  evaluateScalar op0f8495010000
  all_goals try rfl

def op488b93e0000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rbx+224)}, rip := s.rip+7}

theorem op488b93e0000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 224}), 7⟩ s = op488b93e0000000 s := by
  evaluateScalar op488b93e0000000
  all_goals try rfl

def op488b83d8000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+216)}, rip := s.rip+7}

theorem op488b83d8000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 216}), 7⟩ s = op488b83d8000000 s := by
  evaluateScalar op488b83d8000000
  all_goals try rfl

def op4939c1 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r9 s.regs.rax s.flags, rip := s.rip+3}

theorem op4939c1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ s = op4939c1 s := by
  evaluateScalar op4939c1
  all_goals try rfl

def op7303 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+3) else {s with rip := s.rip+2}

theorem op7303_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 3, 2⟩ s = op7303 s := by
  evaluateScalar op7303
  all_goals try rfl

def op4989c1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.rax}, rip := s.rip+3}

theorem op4989c1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩ s = op4989c1 s := by
  evaluateScalar op4989c1
  all_goals try rfl

def op4c8b8388000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rbx+136)}, rip := s.rip+7}

theorem op4c8b8388000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r8) (.mem {base := some .rbx, disp := 136}), 7⟩ s = op4c8b8388000000 s := by
  evaluateScalar op4c8b8388000000
  all_goals try rfl

def op4c8b9bc0000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := s.mem.readSize .q (s.regs.rbx+192)}, rip := s.rip+7}

theorem op4c8b9bc0000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r11) (.mem {base := some .rbx, disp := 192}), 7⟩ s = op4c8b9bc0000000 s := by
  evaluateScalar op4c8b9bc0000000
  all_goals try rfl

def op7317 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+23) else {s with rip := s.rip+2}

theorem op7317_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 23, 2⟩ s = op7317 s := by
  evaluateScalar op7317
  all_goals try rfl

def op4883faff (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx (-1) s.flags, rip := s.rip+4}

theorem op4883faff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩ s = op4883faff s := by
  evaluateScalar op4883faff
  all_goals try rfl

def op7409 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+9) else {s with rip := s.rip+2}

theorem op7409_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 9, 2⟩ s = op7409 s := by
  evaluateScalar op7409
  all_goals try rfl

def op4c39ea (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx s.regs.r13 s.flags, rip := s.rip+3}

theorem op4c39ea_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.reg .r13), 3⟩ s = op4c39ea s := by
  evaluateScalar op4c39ea
  all_goals try rfl

def op0f8566010000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+358) else {s with rip := s.rip+6}

theorem op0f8566010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 358, 6⟩ s = op0f8566010000 s := by
  evaluateScalar op0f8566010000
  all_goals try rfl

def op4c89ea (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r13}, rip := s.rip+3}

theorem op4c89ea_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩ s = op4c89ea s := by
  evaluateScalar op4c89ea
  all_goals try rfl

def ope93e010000 (s : Cpu) : Cpu :=
  {s with rip := s.rip+5+(318)}

theorem ope93e010000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(318)) = true) :
    step ⟨.jmp (.rel 318), 5⟩ s = ope93e010000 s := by
  evaluateScalar ope93e010000
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4d39c8 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 s.regs.r9 s.flags, rip := s.rip+3}

theorem op4d39c8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩ s = op4d39c8 s := by
  evaluateScalar op4d39c8
  all_goals try rfl

def op0f838a000000 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+138) else {s with rip := s.rip+6}

theorem op0f838a000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 138, 6⟩ s = op0f838a000000 s := by
  evaluateScalar op0f838a000000
  all_goals try rfl

def op4d39cb (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r11 s.regs.r9 s.flags, rip := s.rip+3}

theorem op4d39cb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩ s = op4d39cb s := by
  evaluateScalar op4d39cb
  all_goals try rfl

def op0f824c010000 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+332) else {s with rip := s.rip+6}

theorem op0f824c010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b 332, 6⟩ s = op0f824c010000 s := by
  evaluateScalar op0f824c010000
  all_goals try rfl

def op4c39c2 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx s.regs.r8 s.flags, rip := s.rip+3}

theorem op4c39c2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩ s = op4c39c2 s := by
  evaluateScalar op4c39c2
  all_goals try rfl

def op0f853d010000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+317) else {s with rip := s.rip+6}

theorem op0f853d010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 317, 6⟩ s = op0f853d010000 s := by
  evaluateScalar op0f853d010000
  all_goals try rfl

def op4c89c2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r8}, rip := s.rip+3}

theorem op4c89c2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.reg .r8), 3⟩ s = op4c89c2 s := by
  evaluateScalar op4c89c2
  all_goals try rfl

def op488b4348 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+72)}, rip := s.rip+4}

theorem op488b4348_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩ s = op488b4348 s := by
  evaluateScalar op488b4348
  all_goals try rfl

def op480d00000100 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := s.regs.rax ||| 65536}, flags := Flags.logic .q (s.regs.rax ||| 65536) s.undefBit.1 s.flags,rip := s.rip+6}

theorem op480d00000100_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .or .q (.reg .rax) (.imm 65536), 6⟩ s = op480d00000100 s := by
  evaluateScalar op480d00000100
  all_goals try rfl

def op48894348 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+72) s.regs.rax, rip := s.rip+4}

theorem op48894348_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbx, disp := 72}) (.reg .rax), 4⟩ s = op48894348 s := by
  evaluateScalar op48894348
  all_goals try rfl

def op488d7b68 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx + 104}, rip := s.rip+4}

theorem op488d7b68_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rbx, disp := 104}, 4⟩ s = op488d7b68 s := by
  evaluateScalar op488d7b68
  all_goals try rfl

def op4983fbff (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r11 (-1) s.flags, rip := s.rip+4}

theorem op4983fbff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r11) (.imm (-1)), 4⟩ s = op4983fbff s := by
  evaluateScalar op4983fbff
  all_goals try rfl

def op0f849b000000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+155) else {s with rip := s.rip+6}

theorem op0f849b000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 155, 6⟩ s = op0f849b000000 s := by
  evaluateScalar op0f849b000000
  all_goals try rfl

def op488b83a0000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+160)}, rip := s.rip+7}

theorem op488b83a0000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 160}), 7⟩ s = op488b83a0000000 s := by
  evaluateScalar op488b83a0000000
  all_goals try rfl

def op488907 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+0) s.regs.rax, rip := s.rip+3}

theorem op488907_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩ s = op488907 s := by
  evaluateScalar op488907
  all_goals try rfl

def op488b83a8000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+168)}, rip := s.rip+7}

theorem op488b83a8000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 168}), 7⟩ s = op488b83a8000000 s := by
  evaluateScalar op488b83a8000000
  all_goals try rfl

def op48894708 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+8) s.regs.rax, rip := s.rip+4}

theorem op48894708_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .rax), 4⟩ s = op48894708 s := by
  evaluateScalar op48894708
  all_goals try rfl

def op488b83b0000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+176)}, rip := s.rip+7}

theorem op488b83b0000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 176}), 7⟩ s = op488b83b0000000 s := by
  evaluateScalar op488b83b0000000
  all_goals try rfl

def op48894710 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+16) s.regs.rax, rip := s.rip+4}

theorem op48894710_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rax), 4⟩ s = op48894710 s := by
  evaluateScalar op48894710
  all_goals try rfl

def op488b83b8000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+184)}, rip := s.rip+7}

theorem op488b83b8000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 184}), 7⟩ s = op488b83b8000000 s := by
  evaluateScalar op488b83b8000000
  all_goals try rfl

def op48894718 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+24) s.regs.rax, rip := s.rip+4}

theorem op48894718_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .rax), 4⟩ s = op48894718 s := by
  evaluateScalar op48894718
  all_goals try rfl

def op488b83c0000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+192)}, rip := s.rip+7}

theorem op488b83c0000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 192}), 7⟩ s = op488b83c0000000 s := by
  evaluateScalar op488b83c0000000
  all_goals try rfl

def op48894720 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+32) s.regs.rax, rip := s.rip+4}

theorem op48894720_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .rax), 4⟩ s = op48894720 s := by
  evaluateScalar op48894720
  all_goals try rfl

def op488b83c8000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+200)}, rip := s.rip+7}

theorem op488b83c8000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 200}), 7⟩ s = op488b83c8000000 s := by
  evaluateScalar op488b83c8000000
  all_goals try rfl

def op48894728 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+40) s.regs.rax, rip := s.rip+4}

theorem op48894728_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := 40}) (.reg .rax), 4⟩ s = op48894728 s := by
  evaluateScalar op48894728
  all_goals try rfl

def op488b83d0000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+208)}, rip := s.rip+7}

theorem op488b83d0000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 208}), 7⟩ s = op488b83d0000000 s := by
  evaluateScalar op488b83d0000000
  all_goals try rfl

def op48894730 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+48) s.regs.rax, rip := s.rip+4}

theorem op48894730_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax), 4⟩ s = op48894730 s := by
  evaluateScalar op48894730
  all_goals try rfl

def op4d39dd (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r13 s.regs.r11 s.flags, rip := s.rip+3}

theorem op4d39dd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r13) (.reg .r11), 3⟩ s = op4d39dd s := by
  evaluateScalar op4d39dd
  all_goals try rfl

def op741e (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+30) else {s with rip := s.rip+2}

theorem op741e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 30, 2⟩ s = op741e s := by
  evaluateScalar op741e
  all_goals try rfl

def opeb41 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(65)}

theorem opeb41_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(65)) = true) :
    step ⟨.jmp (.rel 65), 2⟩ s = opeb41 s := by
  evaluateScalar opeb41
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op7327 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+39) else {s with rip := s.rip+2}

theorem op7327_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 39, 2⟩ s = op7327 s := by
  evaluateScalar op7327
  all_goals try rfl

def op4c39da (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx s.regs.r11 s.flags, rip := s.rip+3}

theorem op4c39da_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.reg .r11), 3⟩ s = op4c39da s := by
  evaluateScalar op4c39da
  all_goals try rfl

def op0f85b7000000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+183) else {s with rip := s.rip+6}

theorem op0f85b7000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 183, 6⟩ s = op0f85b7000000 s := by
  evaluateScalar op0f85b7000000
  all_goals try rfl

def op4c89da (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r11}, rip := s.rip+3}

theorem op4c89da_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.reg .r11), 3⟩ s = op4c89da s := by
  evaluateScalar op4c89da
  all_goals try rfl

def op4d39c5 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r13 s.regs.r8 s.flags, rip := s.rip+3}

theorem op4d39c5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r13) (.reg .r8), 3⟩ s = op4d39c5 s := by
  evaluateScalar op4d39c5
  all_goals try rfl

def op7525 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+37) else {s with rip := s.rip+2}

theorem op7525_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 37, 2⟩ s = op7525 s := by
  evaluateScalar op7525
  all_goals try rfl

def op48c7c0ffffffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (-1)}, rip := s.rip+7}

theorem op48c7c0ffffffff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩ s = op48c7c0ffffffff s := by
  evaluateScalar op48c7c0ffffffff
  all_goals try rfl

def op488983c0000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+192) s.regs.rax, rip := s.rip+7}

theorem op488983c0000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbx, disp := 192}) (.reg .rax), 7⟩ s = op488983c0000000 s := by
  evaluateScalar op488983c0000000
  all_goals try rfl

def opeb7f (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(127)}

theorem opeb7f_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(127)) = true) :
    step ⟨.jmp (.rel 127), 2⟩ s = opeb7f s := by
  evaluateScalar opeb7f
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op747a (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+122) else {s with rip := s.rip+2}

theorem op747a_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 122, 2⟩ s = op747a s := by
  evaluateScalar op747a
  all_goals try rfl

def op7475 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+117) else {s with rip := s.rip+2}

theorem op7475_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 117, 2⟩ s = op7475 s := by
  evaluateScalar op7475
  all_goals try rfl

def op7405 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+5) else {s with rip := s.rip+2}

theorem op7405_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 5, 2⟩ s = op7405 s := by
  evaluateScalar op7405
  all_goals try rfl

def ope98a000000 (s : Cpu) : Cpu :=
  {s with rip := s.rip+5+(138)}

theorem ope98a000000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(138)) = true) :
    step ⟨.jmp (.rel 138), 5⟩ s = ope98a000000 s := by
  evaluateScalar ope98a000000
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488dbba0000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx + 160}, rip := s.rip+7}

theorem op488dbba0000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rbx, disp := 160}, 7⟩ s = op488dbba0000000 s := by
  evaluateScalar op488dbba0000000
  all_goals try rfl

def op48890f (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+0) s.regs.rcx, rip := s.rip+3}

theorem op48890f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi}) (.reg .rcx), 3⟩ s = op48890f s := by
  evaluateScalar op48890f
  all_goals try rfl

def op48c7470800000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+8) 0, rip := s.rip+8}

theorem op48c7470800000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.imm 0), 8⟩ s = op48c7470800000000 s := by
  evaluateScalar op48c7470800000000
  all_goals try rfl

def op48c7471000000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+16) 0, rip := s.rip+8}

theorem op48c7471000000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.imm 0), 8⟩ s = op48c7471000000000 s := by
  evaluateScalar op48c7471000000000
  all_goals try rfl

def op48c7471800000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+24) 0, rip := s.rip+8}

theorem op48c7471800000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.imm 0), 8⟩ s = op48c7471800000000 s := by
  evaluateScalar op48c7471800000000
  all_goals try rfl

def op4c896f20 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+32) s.regs.r13, rip := s.rip+4}

theorem op4c896f20_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .r13), 4⟩ s = op4c896f20 s := by
  evaluateScalar op4c896f20
  all_goals try rfl

def op488d7f08 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi + 8}, rip := s.rip+4}

theorem op488d7f08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rdi, disp := 8}, 4⟩ s = op488d7f08 s := by
  evaluateScalar op488d7f08
  all_goals try rfl

def op49c7c200000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := 0}, rip := s.rip+7}

theorem op49c7c200000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r10) (.imm 0), 7⟩ s = op49c7c200000000 s := by
  evaluateScalar op49c7c200000000
  all_goals try rfl

def op420fb6441500 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .b (s.mem.readSize .b (s.regs.rbp + s.regs.r10))}, rip := s.rip+6}

theorem op420fb6441500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .d .b .rax (.mem {base := some .rbp, index := some .r10}), 6⟩ s = op420fb6441500 s := by
  evaluateScalar op420fb6441500
  all_goals try rfl

def op42880417 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rdi+s.regs.r10) (Value.trunc .b s.regs.rax), rip := s.rip+4}

theorem op42880417_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rdi, index := some .r10}) (.reg .rax), 4⟩ s = op42880417 s := by
  evaluateScalar op42880417
  all_goals try rfl

def op4939ca (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r10 s.regs.rcx s.flags, rip := s.rip+3}

theorem op4939ca_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r10) (.reg .rcx), 3⟩ s = op4939ca s := by
  evaluateScalar op4939ca
  all_goals try rfl

def op72ee (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+(-18)) else {s with rip := s.rip+2}

theorem op72ee_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b (-18), 2⟩ s = op72ee s := by
  evaluateScalar op72ee
  all_goals try rfl

def op4801cd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+s.regs.rcx}, flags := Flags.add .q s.regs.rbp s.regs.rcx s.flags, rip := s.rip+3}

theorem op4801cd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.reg .rcx), 3⟩ s = op4801cd s := by
  evaluateScalar op4801cd
  all_goals try rfl

def op488d7f20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi + 32}, rip := s.rip+4}

theorem op488d7f20_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rdi, disp := 32}, 4⟩ s = op488d7f20 s := by
  evaluateScalar op488d7f20
  all_goals try rfl

def op48c7c110000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 16}, rip := s.rip+7}

theorem op48c7c110000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.imm 16), 7⟩ s = op48c7c110000000 s := by
  evaluateScalar op48c7c110000000
  all_goals try rfl

def op4c898bd8000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+216) s.regs.r9, rip := s.rip+7}

theorem op4c898bd8000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbx, disp := 216}) (.reg .r9), 7⟩ s = op4c898bd8000000 s := by
  evaluateScalar op4c898bd8000000
  all_goals try rfl

def op488993e0000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+224) s.regs.rdx, rip := s.rip+7}

theorem op488993e0000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbx, disp := 224}) (.reg .rdx), 7⟩ s = op488993e0000000 s := by
  evaluateScalar op488993e0000000
  all_goals try rfl

def op48c7c000000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 0}, rip := s.rip+7}

theorem op48c7c000000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ s = op48c7c000000000 s := by
  evaluateScalar op48c7c000000000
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

def op48c7c00a000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 10}, rip := s.rip+7}

theorem op48c7c00a000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm 10), 7⟩ s = op48c7c00a000000 s := by
  evaluateScalar op48c7c00a000000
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

def op48c7c009000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 9}, rip := s.rip+7}

theorem op48c7c009000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm 9), 7⟩ s = op48c7c009000000 s := by
  evaluateScalar op48c7c009000000
  all_goals try rfl

def op49890424 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+0) s.regs.rax, rip := s.rip+4}

theorem op49890424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩ s = op49890424 s := by
  evaluateScalar op49890424
  all_goals try rfl

def op4989742408 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+8) s.regs.rsi, rip := s.rip+5}

theorem op4989742408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rsi), 5⟩ s = op4989742408 s := by
  evaluateScalar op4989742408
  all_goals try rfl

def op48c7c002000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 2}, rip := s.rip+7}

theorem op48c7c002000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm 2), 7⟩ s = op48c7c002000000 s := by
  evaluateScalar op48c7c002000000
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

end Quic.FrameNewCid.X86_64
