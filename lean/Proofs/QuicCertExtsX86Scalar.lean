import Proofs.QuicCertExtsX86Decode

namespace Quic.CertExts.X86_64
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

def op4156 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.r14), rip := s.rip+2}

theorem op4156_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.push .q (.reg .r14), 2⟩ s = op4156 s := by
  evaluateScalar op4156
  all_goals try rfl

def op4157 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.r15), rip := s.rip+2}

theorem op4157_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.push .q (.reg .r15), 2⟩ s = op4157 s := by
  evaluateScalar op4157
  all_goals try rfl

def op4881ec18050000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-1304}, flags := Flags.sub .q s.regs.rsp 1304 s.flags, rip := s.rip+7}

theorem op4881ec18050000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 1304), 7⟩ s = op4881ec18050000 s := by
  evaluateScalar op4881ec18050000
  all_goals try rfl

def op4889fb (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rdi}, rip := s.rip+3}

theorem op4889fb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ s = op4889fb s := by
  evaluateScalar op4889fb
  all_goals try rfl

def op4989d6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r14 := s.regs.rdx}, rip := s.rip+3}

theorem op4989d6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r14) (.reg .rdx), 3⟩ s = op4989d6 s := by
  evaluateScalar op4989d6
  all_goals try rfl

def op4c8b26 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rsi+0)}, rip := s.rip+3}

theorem op4c8b26_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.mem {base := some .rsi}), 3⟩ s = op4c8b26 s := by
  evaluateScalar op4c8b26
  all_goals try rfl

def op488b6e08 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.mem.readSize .q (s.regs.rsi+8)}, rip := s.rip+4}

theorem op488b6e08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩ s = op488b6e08 s := by
  evaluateScalar op488b6e08
  all_goals try rfl

def op48896c2448 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rbp, rip := s.rip+5}

theorem op48896c2448_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rbp), 5⟩ s = op48896c2448 s := by
  evaluateScalar op48896c2448
  all_goals try rfl

def op48c744245000000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) 0, rip := s.rip+9}

theorem op48c744245000000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.imm 0), 9⟩ s = op48c744245000000000 s := by
  evaluateScalar op48c744245000000000
  all_goals try rfl

def op48c744245800000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+88) 0, rip := s.rip+9}

theorem op48c744245800000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 0), 9⟩ s = op48c744245800000000 s := by
  evaluateScalar op48c744245800000000
  all_goals try rfl

def op4901ec (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+s.regs.rbp}, flags := Flags.add .q s.regs.r12 s.regs.rbp s.flags, rip := s.rip+3}

theorem op4901ec_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r12) (.reg .rbp), 3⟩ s = op4901ec s := by
  evaluateScalar op4901ec
  all_goals try rfl

def op4c8dbc2480000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r15 := s.regs.rsp + 128}, rip := s.rip+8}

theorem op4c8dbc2480000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .r15 {base := some .rsp, disp := 128}, 8⟩ s = op4c8dbc2480000000 s := by
  evaluateScalar op4c8dbc2480000000
  all_goals try rfl

def op4c89e0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r12}, rip := s.rip+3}

theorem op4c89e0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩ s = op4c89e0 s := by
  evaluateScalar op4c89e0
  all_goals try rfl

def op4829e8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.rbp}, flags := Flags.sub .q s.regs.rax s.regs.rbp s.flags, rip := s.rip+3}

theorem op4829e8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (.reg .rbp), 3⟩ s = op4829e8 s := by
  evaluateScalar op4829e8
  all_goals try rfl

def op4889442420 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rax, rip := s.rip+5}

theorem op4889442420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ s = op4889442420 s := by
  evaluateScalar op4889442420
  all_goals try rfl

def op48896c2428 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rbp, rip := s.rip+5}

theorem op48896c2428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rbp), 5⟩ s = op48896c2428 s := by
  evaluateScalar op48896c2428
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

def op488d542430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 48}, rip := s.rip+5}

theorem op488d542430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ s = op488d542430 s := by
  evaluateScalar op488d542430
  all_goals try rfl

def ope89ef3ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-3170)}

theorem ope89ef3ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-3170)) = true) :
    step ⟨.call (.rel (-3170)), 5⟩ s = ope89ef3ffff s := by
  evaluateScalar ope89ef3ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4885c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = op4885c0 s := by
  evaluateScalar op4885c0
  all_goals try rfl

def op0f85f5020000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+757) else {s with rip := s.rip+6}

theorem op0f85f5020000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 757, 6⟩ s = op0f85f5020000 s := by
  evaluateScalar op0f85f5020000
  all_goals try rfl

def op488b4c2430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+48)}, rip := s.rip+5}

theorem op488b4c2430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩ s = op488b4c2430 s := by
  evaluateScalar op488b4c2430
  all_goals try rfl

def op4c8b442438 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rsp+56)}, rip := s.rip+5}

theorem op4c8b442438_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩ s = op4c8b442438 s := by
  evaluateScalar op4c8b442438
  all_goals try rfl

def op4c8b4c2440 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.mem.readSize .q (s.regs.rsp+64)}, rip := s.rip+5}

theorem op4c8b4c2440_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩ s = op4c8b4c2440 s := by
  evaluateScalar op4c8b4c2440
  all_goals try rfl

def op4901e8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.r8+s.regs.rbp}, flags := Flags.add .q s.regs.r8 s.regs.rbp s.flags, rip := s.rip+3}

theorem op4901e8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r8) (.reg .rbp), 3⟩ s = op4901e8 s := by
  evaluateScalar op4901e8
  all_goals try rfl

def op4901e9 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.r9+s.regs.rbp}, flags := Flags.add .q s.regs.r9 s.regs.rbp s.flags, rip := s.rip+3}

theorem op4901e9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r9) (.reg .rbp), 3⟩ s = op4901e9 s := by
  evaluateScalar op4901e9
  all_goals try rfl

def op4883f930 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 48 s.flags, rip := s.rip+4}

theorem op4883f930_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.imm 48), 4⟩ s = op4883f930 s := by
  evaluateScalar op4883f930
  all_goals try rfl

def op0f85d6020000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+726) else {s with rip := s.rip+6}

theorem op0f85d6020000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 726, 6⟩ s = op0f85d6020000 s := by
  evaluateScalar op0f85d6020000
  all_goals try rfl

def op4d39e1 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r9 s.regs.r12 s.flags, rip := s.rip+3}

theorem op4d39e1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r9) (.reg .r12), 3⟩ s = op4d39e1 s := by
  evaluateScalar op4d39e1
  all_goals try rfl

def op0f85cd020000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+717) else {s with rip := s.rip+6}

theorem op0f85cd020000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 717, 6⟩ s = op0f85cd020000 s := by
  evaluateScalar op0f85cd020000
  all_goals try rfl

def op4c89c5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.r8}, rip := s.rip+3}

theorem op4c89c5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.reg .r8), 3⟩ s = op4c89c5 s := by
  evaluateScalar op4c89c5
  all_goals try rfl

def op4c39e5 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp s.regs.r12 s.flags, rip := s.rip+3}

theorem op4c39e5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ s = op4c39e5 s := by
  evaluateScalar op4c39e5
  all_goals try rfl

def op0f84ab020000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+683) else {s with rip := s.rip+6}

theorem op0f84ab020000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 683, 6⟩ s = op0f84ab020000 s := by
  evaluateScalar op0f84ab020000
  all_goals try rfl

def ope83ff3ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-3265)}

theorem ope83ff3ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-3265)) = true) :
    step ⟨.call (.rel (-3265)), 5⟩ s = ope83ff3ffff s := by
  evaluateScalar ope83ff3ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op0f8596020000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+662) else {s with rip := s.rip+6}

theorem op0f8596020000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 662, 6⟩ s = op0f8596020000 s := by
  evaluateScalar op0f8596020000
  all_goals try rfl

def op0f8577020000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+631) else {s with rip := s.rip+6}

theorem op0f8577020000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 631, 6⟩ s = op0f8577020000 s := by
  evaluateScalar op0f8577020000
  all_goals try rfl

def op4d89cd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.r9}, rip := s.rip+3}

theorem op4d89cd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.reg .r9), 3⟩ s = op4d89cd s := by
  evaluateScalar op4d89cd
  all_goals try rfl

def op4c89e8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13}, rip := s.rip+3}

theorem op4c89e8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩ s = op4c89e8 s := by
  evaluateScalar op4c89e8
  all_goals try rfl

def ope8eff2ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-3345)}

theorem ope8eff2ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-3345)) = true) :
    step ⟨.call (.rel (-3345)), 5⟩ s = ope8eff2ffff s := by
  evaluateScalar ope8eff2ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op0f8546020000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+582) else {s with rip := s.rip+6}

theorem op0f8546020000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 582, 6⟩ s = op0f8546020000 s := by
  evaluateScalar op0f8546020000
  all_goals try rfl

def op4883f906 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 6 s.flags, rip := s.rip+4}

theorem op4883f906_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.imm 6), 4⟩ s = op4883f906 s := by
  evaluateScalar op4883f906
  all_goals try rfl

def op0f8527020000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+551) else {s with rip := s.rip+6}

theorem op0f8527020000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 551, 6⟩ s = op0f8527020000 s := by
  evaluateScalar op0f8527020000
  all_goals try rfl

def op4c890424 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+0) s.regs.r8, rip := s.rip+4}

theorem op4c890424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.reg .r8), 4⟩ s = op4c890424 s := by
  evaluateScalar op4c890424
  all_goals try rfl

def op4c89cd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.r9}, rip := s.rip+3}

theorem op4c89cd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.reg .r9), 3⟩ s = op4c89cd s := by
  evaluateScalar op4c89cd
  all_goals try rfl

def op4d29c1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.r9-s.regs.r8}, flags := Flags.sub .q s.regs.r9 s.regs.r8 s.flags, rip := s.rip+3}

theorem op4d29c1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .r9) (.reg .r8), 3⟩ s = op4d29c1 s := by
  evaluateScalar op4d29c1
  all_goals try rfl

def op0f8417020000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+535) else {s with rip := s.rip+6}

theorem op0f8417020000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 535, 6⟩ s = op0f8417020000 s := by
  evaluateScalar op0f8417020000
  all_goals try rfl

def op4c894c2408 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.r9, rip := s.rip+5}

theorem op4c894c2408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r9), 5⟩ s = op4c894c2408 s := by
  evaluateScalar op4c894c2408
  all_goals try rfl

def op4c89c0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r8}, rip := s.rip+3}

theorem op4c89c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩ s = op4c89c0 s := by
  evaluateScalar op4c89c0
  all_goals try rfl

def op31c9 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31c9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = op31c9 s := by
  evaluateScalar op31c9
  all_goals try rfl

def op31d2 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rdx := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31d2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ s = op31d2 s := by
  evaluateScalar op31d2
  all_goals try rfl

def op4c0fb61403 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := Value.trunc .b (s.mem.readSize .b (s.regs.rbx+s.regs.rax))}, rip := s.rip+5}

theorem op4c0fb61403_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .r10 (.mem {base := some .rbx, index := some .rax}), 5⟩ s = op4c0fb61403 s := by
  evaluateScalar op4c0fb61403
  all_goals try rfl

def opf7c180000000 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d (Value.trunc .d s.regs.rcx &&& 128)) s.undefBit.1 s.flags,rip := s.rip+6}

theorem opf7c180000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .d (.reg .rcx) (.imm 128), 6⟩ s = opf7c180000000 s := by
  evaluateScalar opf7c180000000
  all_goals try rfl

def op750d (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+13) else {s with rip := s.rip+2}

theorem op750d_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 13, 2⟩ s = op750d s := by
  evaluateScalar op750d
  all_goals try rfl

def op4981fa80000000 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r10 128 s.flags, rip := s.rip+7}

theorem op4981fa80000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r10) (.imm 128), 7⟩ s = op4981fa80000000 s := by
  evaluateScalar op4981fa80000000
  all_goals try rfl

def op0f84f1010000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+497) else {s with rip := s.rip+6}

theorem op0f84f1010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 497, 6⟩ s = op0f84f1010000 s := by
  evaluateScalar op0f84f1010000
  all_goals try rfl

def op48c1e208 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rdx := s.regs.rdx <<< 8}, flags := Flags.shiftFlags .shl .q s.regs.rdx (s.regs.rdx <<< 8) 8 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op48c1e208_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rdx) (.imm8 8), 4⟩ s = op48c1e208 s := by
  evaluateScalar op48c1e208
  all_goals try rfl

def op4c09d2 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rdx := s.regs.rdx ||| s.regs.r10}, flags := Flags.logic .q (s.regs.rdx ||| s.regs.r10) s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4c09d2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .or .q (.reg .rdx) (.reg .r10), 3⟩ s = op4c09d2 s := by
  evaluateScalar op4c09d2
  all_goals try rfl

def op4c89d1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r10}, rip := s.rip+3}

theorem op4c89d1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.reg .r10), 3⟩ s = op4c89d1 s := by
  evaluateScalar op4c89d1
  all_goals try rfl

def op48ffc0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+1},flags := Flags.inc .q s.regs.rax s.flags,rip := s.rip+3}

theorem op48ffc0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.un .inc .q (.reg .rax), 3⟩ s = op48ffc0 s := by
  evaluateScalar op48ffc0
  all_goals try rfl

def op4839e8 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.rbp s.flags, rip := s.rip+3}

theorem op4839e8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩ s = op4839e8 s := by
  evaluateScalar op4839e8
  all_goals try rfl

def op72d4 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+(-44)) else {s with rip := s.rip+2}

theorem op72d4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b (-44), 2⟩ s = op72d4 s := by
  evaluateScalar op72d4
  all_goals try rfl

def op0f85d3010000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+467) else {s with rip := s.rip+6}

theorem op0f85d3010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 467, 6⟩ s = op0f85d3010000 s := by
  evaluateScalar op0f85d3010000
  all_goals try rfl

def op4889542418 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.rdx, rip := s.rip+5}

theorem op4889542418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩ s = op4889542418 s := by
  evaluateScalar op4889542418
  all_goals try rfl

def op488d842480000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rsp + 128}, rip := s.rip+8}

theorem op488d842480000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rax {base := some .rsp, disp := 128}, 8⟩ s = op488d842480000000 s := by
  evaluateScalar op488d842480000000
  all_goals try rfl

def op4c39f8 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.r15 s.flags, rip := s.rip+3}

theorem op4c39f8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .r15), 3⟩ s = op4c39f8 s := by
  evaluateScalar op4c39f8
  all_goals try rfl

def op7437 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+55) else {s with rip := s.rip+2}

theorem op7437_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 55, 2⟩ s = op7437 s := by
  evaluateScalar op7437
  all_goals try rfl

def op480fb708 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := Value.trunc .w (s.mem.readSize .w (s.regs.rax))}, rip := s.rip+4}

theorem op480fb708_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .w .rcx (.mem {base := some .rax}), 4⟩ s = op480fb708 s := by
  evaluateScalar op480fb708
  all_goals try rfl

def op480fb75002 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := Value.trunc .w (s.mem.readSize .w (s.regs.rax+2))}, rip := s.rip+5}

theorem op480fb75002_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .w .rdx (.mem {base := some .rax, disp := 2}), 5⟩ s = op480fb75002 s := by
  evaluateScalar op480fb75002
  all_goals try rfl

def op4883c004 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+4}, flags := Flags.add .q s.regs.rax 4 s.flags, rip := s.rip+4}

theorem op4883c004_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.imm 4), 4⟩ s = op4883c004 s := by
  evaluateScalar op4883c004
  all_goals try rfl

def op4c39ca (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx s.regs.r9 s.flags, rip := s.rip+3}

theorem op4c39ca_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.reg .r9), 3⟩ s = op4c39ca s := by
  evaluateScalar op4c39ca
  all_goals try rfl

def op75e9 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+(-23)) else {s with rip := s.rip+2}

theorem op75e9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne (-23), 2⟩ s = op75e9 s := by
  evaluateScalar op75e9
  all_goals try rfl

def op4801d9 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+s.regs.rbx}, flags := Flags.add .q s.regs.rcx s.regs.rbx s.flags, rip := s.rip+3}

theorem op4801d9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩ s = op4801d9 s := by
  evaluateScalar op4801d9
  all_goals try rfl

def op4a8d1403 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rbx + s.regs.r8}, rip := s.rip+4}

theorem op4a8d1403_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rbx, index := some .r8}, 4⟩ s = op4a8d1403 s := by
  evaluateScalar op4a8d1403
  all_goals try rfl

def op31f6 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rsi := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31f6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ s = op31f6 s := by
  evaluateScalar op31f6
  all_goals try rfl

def op4c0fb61431 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := Value.trunc .b (s.mem.readSize .b (s.regs.rcx+s.regs.rsi))}, rip := s.rip+5}

theorem op4c0fb61431_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .r10 (.mem {base := some .rcx, index := some .rsi}), 5⟩ s = op4c0fb61431 s := by
  evaluateScalar op4c0fb61431
  all_goals try rfl

def op4c0fb61c32 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := Value.trunc .b (s.mem.readSize .b (s.regs.rdx+s.regs.rsi))}, rip := s.rip+5}

theorem op4c0fb61c32_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .r11 (.mem {base := some .rdx, index := some .rsi}), 5⟩ s = op4c0fb61c32 s := by
  evaluateScalar op4c0fb61c32
  all_goals try rfl

def op4d39d3 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r11 s.regs.r10 s.flags, rip := s.rip+3}

theorem op4d39d3_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩ s = op4d39d3 s := by
  evaluateScalar op4d39d3
  all_goals try rfl

def op75d1 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+(-47)) else {s with rip := s.rip+2}

theorem op75d1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne (-47), 2⟩ s = op75d1 s := by
  evaluateScalar op75d1
  all_goals try rfl

def op48ffc6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+1},flags := Flags.inc .q s.regs.rsi s.flags,rip := s.rip+3}

theorem op48ffc6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.un .inc .q (.reg .rsi), 3⟩ s = op48ffc6 s := by
  evaluateScalar op48ffc6
  all_goals try rfl

def op4c39ce (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rsi s.regs.r9 s.flags, rip := s.rip+3}

theorem op4c39ce_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rsi) (.reg .r9), 3⟩ s = op4c39ce s := by
  evaluateScalar op4c39ce
  all_goals try rfl

def op72e9 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+(-23)) else {s with rip := s.rip+2}

theorem op72e9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b (-23), 2⟩ s = op72e9 s := by
  evaluateScalar op72e9
  all_goals try rfl

def ope98a010000 (s : Cpu) : Cpu :=
  {s with rip := s.rip+5+(394)}

theorem ope98a010000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(394)) = true) :
    step ⟨.jmp (.rel 394), 5⟩ s = ope98a010000 s := by
  evaluateScalar ope98a010000
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48c744241000000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) 0, rip := s.rip+9}

theorem op48c744241000000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 9⟩ s = op48c744241000000000 s := by
  evaluateScalar op48c744241000000000
  all_goals try rfl

def ope8fff1ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-3585)}

theorem ope8fff1ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-3585)) = true) :
    step ⟨.call (.rel (-3585)), 5⟩ s = ope8fff1ffff s := by
  evaluateScalar ope8fff1ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op0f8556010000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+342) else {s with rip := s.rip+6}

theorem op0f8556010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 342, 6⟩ s = op0f8556010000 s := by
  evaluateScalar op0f8556010000
  all_goals try rfl

def op4883f901 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 1 s.flags, rip := s.rip+4}

theorem op4883f901_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩ s = op4883f901 s := by
  evaluateScalar op4883f901
  all_goals try rfl

def op7567 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+103) else {s with rip := s.rip+2}

theorem op7567_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 103, 2⟩ s = op7567 s := by
  evaluateScalar op7567
  all_goals try rfl

def op4c89c8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r9}, rip := s.rip+3}

theorem op4c89c8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩ s = op4c89c8 s := by
  evaluateScalar op4c89c8
  all_goals try rfl

def op4c29c0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r8}, flags := Flags.sub .q s.regs.rax s.regs.r8 s.flags, rip := s.rip+3}

theorem op4c29c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (.reg .r8), 3⟩ s = op4c29c0 s := by
  evaluateScalar op4c29c0
  all_goals try rfl

def op4883f801 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 1 s.flags, rip := s.rip+4}

theorem op4883f801_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ s = op4883f801 s := by
  evaluateScalar op4883f801
  all_goals try rfl

def op0f852b010000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+299) else {s with rip := s.rip+6}

theorem op0f852b010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 299, 6⟩ s = op0f852b010000 s := by
  evaluateScalar op0f852b010000
  all_goals try rfl

def op42803c03ff (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .b (s.mem.readSize .b (s.regs.rbx+s.regs.r8)) (Value.trunc .b (-1)) s.flags, rip := s.rip+5}

theorem op42803c03ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .r8}) (.imm (-1)), 5⟩ s = op42803c03ff s := by
  evaluateScalar op42803c03ff
  all_goals try rfl

def op0f8520010000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+288) else {s with rip := s.rip+6}

theorem op0f8520010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 288, 6⟩ s = op0f8520010000 s := by
  evaluateScalar op0f8520010000
  all_goals try rfl

def op48c744241001000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) 1, rip := s.rip+9}

theorem op48c744241001000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 9⟩ s = op48c744241001000000 s := by
  evaluateScalar op48c744241001000000
  all_goals try rfl

def ope892f1ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-3694)}

theorem ope892f1ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-3694)) = true) :
    step ⟨.call (.rel (-3694)), 5⟩ s = ope892f1ffff s := by
  evaluateScalar ope892f1ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op0f85e9000000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+233) else {s with rip := s.rip+6}

theorem op0f85e9000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 233, 6⟩ s = op0f85e9000000 s := by
  evaluateScalar op0f85e9000000
  all_goals try rfl

def op4883f904 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 4 s.flags, rip := s.rip+4}

theorem op4883f904_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.imm 4), 4⟩ s = op4883f904 s := by
  evaluateScalar op4883f904
  all_goals try rfl

def op0f85ca000000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+202) else {s with rip := s.rip+6}

theorem op0f85ca000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 202, 6⟩ s = op0f85ca000000 s := by
  evaluateScalar op0f85ca000000
  all_goals try rfl

def op4d39e9 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r9 s.regs.r13 s.flags, rip := s.rip+3}

theorem op4d39e9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r9) (.reg .r13), 3⟩ s = op4d39e9 s := by
  evaluateScalar op4d39e9
  all_goals try rfl

def op0f85c1000000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+193) else {s with rip := s.rip+6}

theorem op0f85c1000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 193, 6⟩ s = op0f85c1000000 s := by
  evaluateScalar op0f85c1000000
  all_goals try rfl

def op4c8b1424 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.mem.readSize .q (s.regs.rsp+0)}, rip := s.rip+4}

theorem op4c8b1424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r10) (.mem {base := some .rsp}), 4⟩ s = op4c8b1424 s := by
  evaluateScalar op4c8b1424
  all_goals try rfl

def op4c8b5c2408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5}

theorem op4c8b5c2408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op4c8b5c2408 s := by
  evaluateScalar op4c8b5c2408
  all_goals try rfl

def op66458917 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .w (s.regs.r15) (Value.trunc .w s.regs.r10), rip := s.rip+4}

theorem op66458917_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .w (.mem {base := some .r15}) (.reg .r10), 4⟩ s = op66458917 s := by
  evaluateScalar op66458917
  all_goals try rfl

def op6645895f02 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .w (s.regs.r15+2) (Value.trunc .w s.regs.r11), rip := s.rip+5}

theorem op6645895f02_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .w (.mem {base := some .r15, disp := 2}) (.reg .r11), 5⟩ s = op6645895f02 s := by
  evaluateScalar op6645895f02
  all_goals try rfl

def op4983c704 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r15 := s.regs.r15+4}, flags := Flags.add .q s.regs.r15 4 s.flags, rip := s.rip+4}

theorem op4983c704_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r15) (.imm 4), 4⟩ s = op4983c704 s := by
  evaluateScalar op4983c704
  all_goals try rfl

def op4983fb0a (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r11 10 s.flags, rip := s.rip+4}

theorem op4983fb0a_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r11) (.imm 10), 4⟩ s = op4983fb0a s := by
  evaluateScalar op4983fb0a
  all_goals try rfl

def op7536 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+54) else {s with rip := s.rip+2}

theorem op7536_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 54, 2⟩ s = op7536 s := by
  evaluateScalar op7536
  all_goals try rfl

def op48b801015aa283010401 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 73185158820921601}, rip := s.rip+10}

theorem op48b801015aa283010401_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm 73185158820921601), 10⟩ s = op48b801015aa283010401 s := by
  evaluateScalar op48b801015aa283010401
  all_goals try rfl

def op4839442418 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+24)) (Value.trunc .q s.regs.rax) s.flags, rip := s.rip+5}

theorem op4839442418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩ s = op4839442418 s := by
  evaluateScalar op4839442418
  all_goals try rfl

def op7525 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+37) else {s with rip := s.rip+2}

theorem op7525_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 37, 2⟩ s = op7525 s := by
  evaluateScalar op7525
  all_goals try rfl

def op42803c132b (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .b (s.mem.readSize .b (s.regs.rbx+s.regs.r10)) (Value.trunc .b 43) s.flags, rip := s.rip+5}

theorem op42803c132b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .r10}) (.imm 43), 5⟩ s = op42803c132b s := by
  evaluateScalar op42803c132b
  all_goals try rfl

def op751e (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+30) else {s with rip := s.rip+2}

theorem op751e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 30, 2⟩ s = op751e s := by
  evaluateScalar op751e
  all_goals try rfl

def op42807c130106 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .b (s.mem.readSize .b (s.regs.rbx+s.regs.r10+1)) (Value.trunc .b 6) s.flags, rip := s.rip+6}

theorem op42807c130106_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .r10, disp := 1}) (.imm 6), 6⟩ s = op42807c130106 s := by
  evaluateScalar op42807c130106
  all_goals try rfl

def op7516 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+22) else {s with rip := s.rip+2}

theorem op7516_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 22, 2⟩ s = op7516 s := by
  evaluateScalar op7516
  all_goals try rfl

def op4c2b442448 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.r8-(s.mem.readSize .q (s.regs.rsp+72))}, flags := Flags.sub .q s.regs.r8 (s.mem.readSize .q (s.regs.rsp+72)) s.flags, rip := s.rip+5}

theorem op4c2b442448_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .r8) (.mem {base := some .rsp, disp := 72}), 5⟩ s = op4c2b442448 s := by
  evaluateScalar op4c2b442448
  all_goals try rfl

def op4c2b4c2448 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.r9-(s.mem.readSize .q (s.regs.rsp+72))}, flags := Flags.sub .q s.regs.r9 (s.mem.readSize .q (s.regs.rsp+72)) s.flags, rip := s.rip+5}

theorem op4c2b4c2448_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .r9) (.mem {base := some .rsp, disp := 72}), 5⟩ s = op4c2b4c2448 s := by
  evaluateScalar op4c2b4c2448
  all_goals try rfl

def op4c89442450 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) s.regs.r8, rip := s.rip+5}

theorem op4c89442450_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .r8), 5⟩ s = op4c89442450 s := by
  evaluateScalar op4c89442450
  all_goals try rfl

def op4c894c2458 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+88) s.regs.r9, rip := s.rip+5}

theorem op4c894c2458_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .r9), 5⟩ s = op4c894c2458 s := by
  evaluateScalar op4c894c2458
  all_goals try rfl

def opeb51 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(81)}

theorem opeb51_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(81)) = true) :
    step ⟨.jmp (.rel 81), 2⟩ s = opeb51 s := by
  evaluateScalar opeb51
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48837c241000 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+16)) (Value.trunc .q 0) s.flags, rip := s.rip+6}

theorem op48837c241000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 6⟩ s = op48837c241000 s := by
  evaluateScalar op48837c241000
  all_goals try rfl

def op7449 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+73) else {s with rip := s.rip+2}

theorem op7449_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 73, 2⟩ s = op7449 s := by
  evaluateScalar op7449
  all_goals try rfl

def op4983fb03 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r11 3 s.flags, rip := s.rip+4}

theorem op4983fb03_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r11) (.imm 3), 4⟩ s = op4983fb03 s := by
  evaluateScalar op4983fb03
  all_goals try rfl

def op7561 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+97) else {s with rip := s.rip+2}

theorem op7561_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 97, 2⟩ s = op7561 s := by
  evaluateScalar op7561
  all_goals try rfl

def op4901da (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.r10+s.regs.rbx}, flags := Flags.add .q s.regs.r10 s.regs.rbx s.flags, rip := s.rip+3}

theorem op4901da_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r10) (.reg .rbx), 3⟩ s = op4901da s := by
  evaluateScalar op4901da
  all_goals try rfl

def op490fb602 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .b (s.mem.readSize .b (s.regs.r10))}, rip := s.rip+4}

theorem op490fb602_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .rax (.mem {base := some .r10}), 4⟩ s = op490fb602 s := by
  evaluateScalar op490fb602
  all_goals try rfl

def op490fb64a01 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := Value.trunc .b (s.mem.readSize .b (s.regs.r10+1))}, rip := s.rip+5}

theorem op490fb64a01_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .rcx (.mem {base := some .r10, disp := 1}), 5⟩ s = op490fb64a01 s := by
  evaluateScalar op490fb64a01
  all_goals try rfl

def op490fb65202 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := Value.trunc .b (s.mem.readSize .b (s.regs.r10+2))}, rip := s.rip+5}

theorem op490fb65202_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .rdx (.mem {base := some .r10, disp := 2}), 5⟩ s = op490fb65202 s := by
  evaluateScalar op490fb65202
  all_goals try rfl

def op88442460 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+96) (Value.trunc .b s.regs.rax), rip := s.rip+4}

theorem op88442460_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rsp, disp := 96}) (.reg .rax), 4⟩ s = op88442460 s := by
  evaluateScalar op88442460
  all_goals try rfl

def op884c2461 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+97) (Value.trunc .b s.regs.rcx), rip := s.rip+4}

theorem op884c2461_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rsp, disp := 97}) (.reg .rcx), 4⟩ s = op884c2461 s := by
  evaluateScalar op884c2461
  all_goals try rfl

def op88542462 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+98) (Value.trunc .b s.regs.rdx), rip := s.rip+4}

theorem op88542462_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rsp, disp := 98}) (.reg .rdx), 4⟩ s = op88542462 s := by
  evaluateScalar op88542462
  all_goals try rfl

def op4c895c2468 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+104) s.regs.r11, rip := s.rip+5}

theorem op4c895c2468_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r11), 5⟩ s = op4c895c2468 s := by
  evaluateScalar op4c895c2468
  all_goals try rfl

def op488d7c2460 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp + 96}, rip := s.rip+5}

theorem op488d7c2460_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rsp, disp := 96}, 5⟩ s = op488d7c2460 s := by
  evaluateScalar op488d7c2460
  all_goals try rfl

def op488d742468 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 104}, rip := s.rip+5}

theorem op488d742468_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 104}, 5⟩ s = op488d742468 s := by
  evaluateScalar op488d742468
  all_goals try rfl

def op488d542470 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 112}, rip := s.rip+5}

theorem op488d542470_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩ s = op488d542470 s := by
  evaluateScalar op488d542470
  all_goals try rfl

def ope88bfcffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-885)}

theorem ope88bfcffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-885)) = true) :
    step ⟨.call (.rel (-885)), 5⟩ s = ope88bfcffff s := by
  evaluateScalar ope88bfcffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op7526 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+38) else {s with rip := s.rip+2}

theorem op7526_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 38, 2⟩ s = op7526 s := by
  evaluateScalar op7526
  all_goals try rfl

def op48837c247000 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+112)) (Value.trunc .q 0) s.flags, rip := s.rip+6}

theorem op48837c247000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 112}) (.imm 0), 6⟩ s = op48837c247000 s := by
  evaluateScalar op48837c247000
  all_goals try rfl

def op741e (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+30) else {s with rip := s.rip+2}

theorem op741e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 30, 2⟩ s = op741e s := by
  evaluateScalar op741e
  all_goals try rfl

def op4c89ed (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.r13}, rip := s.rip+3}

theorem op4c89ed_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.reg .r13), 3⟩ s = op4c89ed s := by
  evaluateScalar op4c89ed
  all_goals try rfl

def ope94cfdffff (s : Cpu) : Cpu :=
  {s with rip := s.rip+5+(-692)}

theorem ope94cfdffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-692)) = true) :
    step ⟨.jmp (.rel (-692)), 5⟩ s = ope94cfdffff s := by
  evaluateScalar ope94cfdffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4c8b442450 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rsp+80)}, rip := s.rip+5}

theorem op4c8b442450_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩ s = op4c8b442450 s := by
  evaluateScalar op4c8b442450
  all_goals try rfl

def op4c8b4c2458 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.mem.readSize .q (s.regs.rsp+88)}, rip := s.rip+5}

theorem op4c8b4c2458_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 88}), 5⟩ s = op4c8b4c2458 s := by
  evaluateScalar op4c8b4c2458
  all_goals try rfl

def op4d85c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.r8 s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4d85c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩ s = op4d85c0 s := by
  evaluateScalar op4d85c0
  all_goals try rfl

def op7407 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+7) else {s with rip := s.rip+2}

theorem op7407_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 7, 2⟩ s = op7407 s := by
  evaluateScalar op7407
  all_goals try rfl

def opb901000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 1}, rip := s.rip+5}

theorem opb901000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩ s = opb901000000 s := by
  evaluateScalar opb901000000
  all_goals try rfl

def opeb08 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(8)}

theorem opeb08_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(8)) = true) :
    step ⟨.jmp (.rel 8), 2⟩ s = opeb08 s := by
  evaluateScalar opeb08
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4531c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r8 := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+3}

theorem op4531c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ s = op4531c0 s := by
  evaluateScalar op4531c0
  all_goals try rfl

def op4531c9 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r9 := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+3}

theorem op4531c9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ s = op4531c9 s := by
  evaluateScalar op4531c9
  all_goals try rfl

def op49890e (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+0) s.regs.rcx, rip := s.rip+3}

theorem op49890e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r14}) (.reg .rcx), 3⟩ s = op49890e s := by
  evaluateScalar op49890e
  all_goals try rfl

def op4d894608 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+8) s.regs.r8, rip := s.rip+4}

theorem op4d894608_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.reg .r8), 4⟩ s = op4d894608 s := by
  evaluateScalar op4d894608
  all_goals try rfl

def op4d894e10 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+16) s.regs.r9, rip := s.rip+4}

theorem op4d894e10_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .r9), 4⟩ s = op4d894e10 s := by
  evaluateScalar op4d894e10
  all_goals try rfl

def op31c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = op31c0 s := by
  evaluateScalar op31c0
  all_goals try rfl

def op4881c418050000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+1304}, flags := Flags.add .q s.regs.rsp 1304 s.flags, rip := s.rip+7}

theorem op4881c418050000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 1304), 7⟩ s = op4881c418050000 s := by
  evaluateScalar op4881c418050000
  all_goals try rfl

def op415f (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, r15 := s.mem.readSize .q s.regs.rsp}, rip := s.rip+2}

theorem op415f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.pop .q (.reg .r15), 2⟩ s = op415f s := by
  evaluateScalar op415f
  all_goals try rfl

def op415e (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8, r14 := s.mem.readSize .q s.regs.rsp}, rip := s.rip+2}

theorem op415e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.pop .q (.reg .r14), 2⟩ s = op415e s := by
  evaluateScalar op415e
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
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

end Quic.CertExts.X86_64
