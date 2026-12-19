import Proofs.QuicV3X86_64Width
import Proofs.QuicAckFrameX86Decode

namespace Quic.AckFrame.X86_64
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

def op4883ec38 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-56}, flags := Flags.sub .q s.regs.rsp 56 s.flags, rip := s.rip+4}

theorem op4883ec38_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ s = op4883ec38 s := by
  evaluateScalar op4883ec38
  all_goals try rfl

def op4989d4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdx}, rip := s.rip+3}

theorem op4989d4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ s = op4989d4 s := by
  evaluateScalar op4989d4
  all_goals try rfl

def op4889f5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rsi}, rip := s.rip+3}

theorem op4889f5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ s = op4889f5 s := by
  evaluateScalar op4889f5
  all_goals try rfl

def op488d5f50 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rdi + 80}, rip := s.rip+4}

theorem op488d5f50_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rbx {base := some .rdi, disp := 80}, 4⟩ s = op488d5f50 s := by
  evaluateScalar op488d5f50
  all_goals try rfl

def op4989cd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rcx}, rip := s.rip+3}

theorem op4989cd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩ s = op4989cd s := by
  evaluateScalar op4989cd
  all_goals try rfl

def op488b0e (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsi+0)}, rip := s.rip+3}

theorem op488b0e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ s = op488b0e s := by
  evaluateScalar op488b0e
  all_goals try rfl

def opb8a0040000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 1184}, rip := s.rip+5}

theorem opb8a0040000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 1184), 5⟩ s = opb8a0040000 s := by
  evaluateScalar opb8a0040000
  all_goals try rfl

def op4829c8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.rcx}, flags := Flags.sub .q s.regs.rax s.regs.rcx s.flags, rip := s.rip+3}

theorem op4829c8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ s = op4829c8 s := by
  evaluateScalar op4829c8
  all_goals try rfl

def op4883f828 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 40 s.flags, rip := s.rip+4}

theorem op4883f828_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.imm 40), 4⟩ s = op4883f828 s := by
  evaluateScalar op4883f828
  all_goals try rfl

def op0f8235020000 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+565) else {s with rip := s.rip+6}

theorem op0f8235020000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b 565, 6⟩ s = op0f8235020000 s := by
  evaluateScalar op0f8235020000
  all_goals try rfl

def op4c8b4748 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rdi+72)}, rip := s.rip+4}

theorem op4c8b4748_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 72}), 4⟩ s = op4c8b4748 s := by
  evaluateScalar op4c8b4748
  all_goals try rfl

def op49ffc8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.r8-1}, flags := Flags.dec .q s.regs.r8 s.flags,rip := s.rip+3}

theorem op49ffc8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.un .dec .q (.reg .r8), 3⟩ s = op49ffc8 s := by
  evaluateScalar op49ffc8
  all_goals try rfl

def op4883e820 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-32}, flags := Flags.sub .q s.regs.rax 32 s.flags, rip := s.rip+4}

theorem op4883e820_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (.imm 32), 4⟩ s = op4883e820 s := by
  evaluateScalar op4883e820
  all_goals try rfl

def op48c1e804 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rax := s.regs.rax >>> 4}, flags := Flags.shiftFlags .shr .q s.regs.rax (s.regs.rax >>> 4) 4 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op48c1e804_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shr .q (.reg .rax) (.imm8 4), 4⟩ s = op48c1e804 s := by
  evaluateScalar op48c1e804
  all_goals try rfl

def op4c39c0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.r8 s.flags, rip := s.rip+3}

theorem op4c39c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ s = op4c39c0 s := by
  evaluateScalar op4c39c0
  all_goals try rfl

def op7303 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+3) else {s with rip := s.rip+2}

theorem op7303_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 3, 2⟩ s = op7303 s := by
  evaluateScalar op7303
  all_goals try rfl

def op4989c0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rax}, rip := s.rip+3}

theorem op4989c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩ s = op4989c0 s := by
  evaluateScalar op4989c0
  all_goals try rfl

def op4c89442408 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.r8, rip := s.rip+5}

theorem op4c89442408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r8), 5⟩ s = op4c89442408 s := by
  evaluateScalar op4c89442408
  all_goals try rfl

def op498d3c0c (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12 + s.regs.rcx}, rip := s.rip+4}

theorem op498d3c0c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .r12, index := some .rcx}, 4⟩ s = op498d3c0c s := by
  evaluateScalar op498d3c0c
  all_goals try rfl

def opc60702 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.rdi 2, rip := s.rip+3}

theorem opc60702_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rdi}) (.imm 2), 3⟩ s = opc60702 s := by
  evaluateScalar opc60702
  all_goals try rfl

def op48ffc7 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+1},flags := Flags.inc .q s.regs.rdi s.flags,rip := s.rip+3}

theorem op48ffc7_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.un .inc .q (.reg .rdi), 3⟩ s = op48ffc7 s := by
  evaluateScalar op48ffc7
  all_goals try rfl

def op488b7308 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rbx+8)}, rip := s.rip+4}

theorem op488b7308_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩ s = op488b7308 s := by
  evaluateScalar op488b7308
  all_goals try rfl

def op4889742410 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rsi, rip := s.rip+5}

theorem op4889742410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩ s = op4889742410 s := by
  evaluateScalar op4889742410
  all_goals try rfl

def op48c744241808000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) 8, rip := s.rip+9}

theorem op48c744241808000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩ s = op48c744241808000000 s := by
  evaluateScalar op48c744241808000000
  all_goals try rfl

def op48897c2430 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdi, rip := s.rip+5}

theorem op48897c2430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ s = op48897c2430 s := by
  evaluateScalar op48897c2430
  all_goals try rfl

def op488d7c2410 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp + 16}, rip := s.rip+5}

theorem op488d7c2410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩ s = op488d7c2410 s := by
  evaluateScalar op488d7c2410
  all_goals try rfl

def op488d742418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 24}, rip := s.rip+5}

theorem op488d742418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ s = op488d742418 s := by
  evaluateScalar op488d742418
  all_goals try rfl

def op488d542420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 32}, rip := s.rip+5}

theorem op488d542420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ s = op488d542420 s := by
  evaluateScalar op488d542420
  all_goals try rfl

def ope833fffeff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-65741)}

theorem ope833fffeff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-65741)) = true) :
    step ⟨.call (.rel (-65741)), 5⟩ s = ope833fffeff s := by
  evaluateScalar ope833fffeff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op85c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags, rip := s.rip+2}

theorem op85c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ s = op85c0 s := by
  evaluateScalar op85c0
  all_goals try rfl

def op7402 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem op7402_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 2, 2⟩ s = op7402 s := by
  evaluateScalar op7402
  all_goals try rfl

def op488b7c2430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+48)}, rip := s.rip+5}

theorem op488b7c2430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩ s = op488b7c2430 s := by
  evaluateScalar op488b7c2430
  all_goals try rfl

def op488d742428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 40}, rip := s.rip+5}

theorem op488d742428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ s = op488d742428 s := by
  evaluateScalar op488d742428
  all_goals try rfl

def op488b542420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+32)}, rip := s.rip+5}

theorem op488b542420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ s = op488b542420 s := by
  evaluateScalar op488b542420
  all_goals try rfl

def op4889d1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3}

theorem op4889d1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op4889d1 s := by
  evaluateScalar op4889d1
  all_goals try rfl

def op4889f8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip+3}

theorem op4889f8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = op4889f8 s := by
  evaluateScalar op4889f8
  all_goals try rfl

def op31f6 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rsi := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31f6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ s = op31f6 s := by
  evaluateScalar op31f6
  all_goals try rfl

def op48837d1002 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbp+16)) (Value.trunc .q 2) s.flags, rip := s.rip+5}

theorem op48837d1002_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rbp, disp := 16}) (.imm 2), 5⟩ s = op48837d1002 s := by
  evaluateScalar op48837d1002
  all_goals try rfl

def op751e (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+30) else {s with rip := s.rip+2}

theorem op751e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 30, 2⟩ s = op751e s := by
  evaluateScalar op751e
  all_goals try rfl

def op488b7508 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rbp+8)}, rip := s.rip+4}

theorem op488b7508_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp, disp := 8}), 4⟩ s = op488b7508 s := by
  evaluateScalar op488b7508
  all_goals try rfl

def op482b73d0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi-(s.mem.readSize .q (s.regs.rbx+18446744073709551568#64))}, flags := Flags.sub .q s.regs.rsi (s.mem.readSize .q (s.regs.rbx+18446744073709551568#64)) s.flags, rip := s.rip+4}

theorem op482b73d0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx, disp := (-48)}), 4⟩ s = op482b73d0 s := by
  evaluateScalar op482b73d0
  all_goals try rfl

def op7302 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem op7302_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 2, 2⟩ s = op7302 s := by
  evaluateScalar op7302
  all_goals try rfl

def op48c1ee03 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rsi := s.regs.rsi >>> 3}, flags := Flags.shiftFlags .shr .q s.regs.rsi (s.regs.rsi >>> 3) 3 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op48c1ee03_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shr .q (.reg .rsi) (.imm8 3), 4⟩ s = op48c1ee03 s := by
  evaluateScalar op48c1ee03
  all_goals try rfl

def op4881feffffff3f (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rsi 1073741823 s.flags, rip := s.rip+7}

theorem op4881feffffff3f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rsi) (.imm 1073741823), 7⟩ s = op4881feffffff3f s := by
  evaluateScalar op4881feffffff3f
  all_goals try rfl

def op7605 (s : Cpu) : Cpu :=
  if Cc.be.eval s.flags then s.setRipChecked (s.rip+2+5) else {s with rip := s.rip+2}

theorem op7605_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .be 5, 2⟩ s = op7605 s := by
  evaluateScalar op7605
  all_goals try rfl

def opbeffffff3f (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := Value.trunc .d 1073741823}, rip := s.rip+5}

theorem opbeffffff3f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rsi) (.imm 1073741823), 5⟩ s = opbeffffff3f s := by
  unfold opbeffffff3f
  suffices gen : ∀ v : Val, step ⟨.mov .d (.reg .rsi) (.imm v), 5⟩ s =
      {s with regs := {s.regs with rsi := Value.trunc .d v}, rip := s.rip+5} from gen _
  intro v
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.set,Value.trunc,Value.writeView,Size.mask,
    BitVec.and_assoc,BitVec.and_self,h0]

def op4889c7 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax}, rip := s.rip+3}

theorem op4889c7_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ s = op4889c7 s := by
  evaluateScalar op4889c7
  all_goals try rfl

def ope8c5fefeff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-65851)}

theorem ope8c5fefeff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-65851)) = true) :
    step ⟨.call (.rel (-65851)), 5⟩ s = ope8c5fefeff s := by
  evaluateScalar ope8c5fefeff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b742408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5}

theorem op488b742408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op488b742408 s := by
  evaluateScalar op488b742408
  all_goals try rfl

def ope879fefeff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-65927)}

theorem ope879fefeff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-65927)) = true) :
    step ⟨.call (.rel (-65927)), 5⟩ s = ope879fefeff s := by
  evaluateScalar ope879fefeff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op482b33 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi-(s.mem.readSize .q (s.regs.rbx))}, flags := Flags.sub .q s.regs.rsi (s.mem.readSize .q (s.regs.rbx)) s.flags, rip := s.rip+3}

theorem op482b33_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx}), 3⟩ s = op482b33 s := by
  evaluateScalar op482b33
  all_goals try rfl

def ope82bfefeff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-66005)}

theorem ope82bfefeff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-66005)) = true) :
    step ⟨.call (.rel (-66005)), 5⟩ s = ope82bfefeff s := by
  evaluateScalar ope82bfefeff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48837c240800 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+8)) (Value.trunc .q 0) s.flags, rip := s.rip+6}

theorem op48837c240800_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 6⟩ s = op48837c240800 s := by
  evaluateScalar op48837c240800
  all_goals try rfl

def op0f84ae000000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+174) else {s with rip := s.rip+6}

theorem op0f84ae000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 174, 6⟩ s = op0f84ae000000 s := by
  evaluateScalar op0f84ae000000
  all_goals try rfl

def op488b33 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rbx+0)}, rip := s.rip+3}

theorem op488b33_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx}), 3⟩ s = op488b33 s := by
  evaluateScalar op488b33
  all_goals try rfl

def op4883c310 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rbx+16}, flags := Flags.add .q s.regs.rbx 16 s.flags, rip := s.rip+4}

theorem op4883c310_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbx) (.imm 16), 4⟩ s = op4883c310 s := by
  evaluateScalar op4883c310
  all_goals try rfl

def op482b7308 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi-(s.mem.readSize .q (s.regs.rbx+8))}, flags := Flags.sub .q s.regs.rsi (s.mem.readSize .q (s.regs.rbx+8)) s.flags, rip := s.rip+4}

theorem op482b7308_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩ s = op482b7308 s := by
  evaluateScalar op482b7308
  all_goals try rfl

def op4883ee02 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi-2}, flags := Flags.sub .q s.regs.rsi 2 s.flags, rip := s.rip+4}

theorem op4883ee02_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsi) (.imm 2), 4⟩ s = op4883ee02 s := by
  evaluateScalar op4883ee02
  all_goals try rfl

def ope8c9fdfeff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-66103)}

theorem ope8c9fdfeff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-66103)) = true) :
    step ⟨.call (.rel (-66103)), 5⟩ s = ope8c9fdfeff s := by
  evaluateScalar ope8c9fdfeff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def ope87bfdfeff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-66181)}

theorem ope87bfdfeff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-66181)) = true) :
    step ⟨.call (.rel (-66181)), 5⟩ s = ope87bfdfeff s := by
  evaluateScalar ope87bfdfeff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48ff4c2408 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) ((s.mem.readSize .q (s.regs.rsp+8))-1), flags := Flags.dec .q (s.mem.readSize .q (s.regs.rsp+8)) s.flags, rip := s.rip+5}

theorem op48ff4c2408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.un .dec .q (.mem {base := some .rsp, disp := 8}), 5⟩ s = op48ff4c2408 s := by
  evaluateScalar op48ff4c2408
  all_goals try rfl

def ope946ffffff (s : Cpu) : Cpu :=
  {s with rip := s.rip+5+(-186)}

theorem ope946ffffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-186)) = true) :
    step ⟨.jmp (.rel (-186)), 5⟩ s = ope946ffffff s := by
  evaluateScalar ope946ffffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4c29e0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r12}, flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags, rip := s.rip+3}

theorem op4c29e0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩ s = op4c29e0 s := by
  evaluateScalar op4c29e0
  all_goals try rfl

def opeb02 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(2)}

theorem opeb02_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(2)) = true) :
    step ⟨.jmp (.rel 2), 2⟩ s = opeb02 s := by
  evaluateScalar opeb02
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op31c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = op31c0 s := by
  evaluateScalar op31c0
  all_goals try rfl

def op49894500 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+0) s.regs.rax, rip := s.rip+4}

theorem op49894500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩ s = op49894500 s := by
  evaluateScalar op49894500
  all_goals try rfl

def op4883c438 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+56}, flags := Flags.add .q s.regs.rsp 56 s.flags, rip := s.rip+4}

theorem op4883c438_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ s = op4883c438 s := by
  evaluateScalar op4883c438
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

end Quic.AckFrame.X86_64
