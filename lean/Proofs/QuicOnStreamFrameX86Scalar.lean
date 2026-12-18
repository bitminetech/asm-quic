import Proofs.QuicOnStreamFrameX86Decode

namespace Quic.OnStreamFrame.X86_64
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

def op4883ec28 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-40}, flags := Flags.sub .q s.regs.rsp 40 s.flags, rip := s.rip+4}

theorem op4883ec28_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ s = op4883ec28 s := by
  evaluateScalar op4883ec28
  all_goals try rfl

def op4989ff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r15 := s.regs.rdi}, rip := s.rip+3}

theorem op4989ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ s = op4989ff s := by
  evaluateScalar op4989ff
  all_goals try rfl

def op4989f4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rsi}, rip := s.rip+3}

theorem op4989f4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩ s = op4989f4 s := by
  evaluateScalar op4989f4
  all_goals try rfl

def op4989d5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rdx}, rip := s.rip+3}

theorem op4989d5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩ s = op4989d5 s := by
  evaluateScalar op4989d5
  all_goals try rfl

def op4989ce (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r14 := s.regs.rcx}, rip := s.rip+3}

theorem op4989ce_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩ s = op4989ce s := by
  evaluateScalar op4989ce
  all_goals try rfl

def op498b5c2410 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.mem.readSize .q (s.regs.r12+16)}, rip := s.rip+5}

theorem op498b5c2410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbx) (.mem {base := some .r12, disp := 16}), 5⟩ s = op498b5c2410 s := by
  evaluateScalar op498b5c2410
  all_goals try rfl

def op49035c2418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rbx+(s.mem.readSize .q (s.regs.r12+24))}, flags := Flags.add .q s.regs.rbx (s.mem.readSize .q (s.regs.r12+24)) s.flags, rip := s.rip+5}

theorem op49035c2418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbx) (.mem {base := some .r12, disp := 24}), 5⟩ s = op49035c2418 s := by
  evaluateScalar op49035c2418
  all_goals try rfl

def op0f82a4000000 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+164) else {s with rip := s.rip+6}

theorem op0f82a4000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b 164, 6⟩ s = op0f82a4000000 s := by
  evaluateScalar op0f82a4000000
  all_goals try rfl

def op4889d8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbx}, rip := s.rip+3}

theorem op4889d8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩ s = op4889d8 s := by
  evaluateScalar op4889d8
  all_goals try rfl

def op48c1e83e (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rax := s.regs.rax >>> 62}, flags := Flags.shiftFlags .shr .q s.regs.rax (s.regs.rax >>> 62) 62 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op48c1e83e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shr .q (.reg .rax) (.imm8 62), 4⟩ s = op48c1e83e s := by
  evaluateScalar op48c1e83e
  all_goals try rfl

def op0f8597000000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+151) else {s with rip := s.rip+6}

theorem op0f8597000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 151, 6⟩ s = op0f8597000000 s := by
  evaluateScalar op0f8597000000
  all_goals try rfl

def op4c89f2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r14}, rip := s.rip+3}

theorem op4c89f2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩ s = op4c89f2 s := by
  evaluateScalar op4c89f2
  all_goals try rfl

def ope8f1fdffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-527)}

theorem ope8f1fdffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-527)) = true) :
    step ⟨.call (.rel (-527)), 5⟩ s = ope8f1fdffff s := by
  evaluateScalar ope8f1fdffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op498b6e08 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.mem.readSize .q (s.regs.r14+8)}, rip := s.rip+4}

theorem op498b6e08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.mem {base := some .r14, disp := 8}), 4⟩ s = op498b6e08 s := by
  evaluateScalar op498b6e08
  all_goals try rfl

def op4885ed (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rbp s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885ed_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩ s = op4885ed s := by
  evaluateScalar op4885ed
  all_goals try rfl

def op0f8491000000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+145) else {s with rip := s.rip+6}

theorem op0f8491000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 145, 6⟩ s = op0f8491000000 s := by
  evaluateScalar op0f8491000000
  all_goals try rfl

def op4c01fd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+s.regs.r15}, flags := Flags.add .q s.regs.rbp s.regs.r15 s.flags, rip := s.rip+3}

theorem op4c01fd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩ s = op4c01fd s := by
  evaluateScalar op4c01fd
  all_goals try rfl

def op48f7453000010000 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rbp+48)) &&& 256) s.undefBit.1 s.flags, rip := s.rip+8}

theorem op48f7453000010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 256), 8⟩ s = op48f7453000010000 s := by
  evaluateScalar op48f7453000010000
  all_goals try rfl

def op0f8580000000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+128) else {s with rip := s.rip+6}

theorem op0f8580000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 128, 6⟩ s = op0f8580000000 s := by
  evaluateScalar op0f8580000000
  all_goals try rfl

def op498b442428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r12+40)}, rip := s.rip+5}

theorem op498b442428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 40}), 5⟩ s = op498b442428 s := by
  evaluateScalar op498b442428
  all_goals try rfl

def op48895c2410 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rbx, rip := s.rip+5}

theorem op48895c2410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rbx), 5⟩ s = op48895c2410 s := by
  evaluateScalar op48895c2410
  all_goals try rfl

def op4889442418 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.rax, rip := s.rip+5}

theorem op4889442418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩ s = op4889442418 s := by
  evaluateScalar op4889442418
  all_goals try rfl

def op4889ef (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp}, rip := s.rip+3}

theorem op4889ef_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ s = op4889ef s := by
  evaluateScalar op4889ef
  all_goals try rfl

def op498b3424 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.r12+0)}, rip := s.rip+4}

theorem op498b3424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem {base := some .r12}), 4⟩ s = op498b3424 s := by
  evaluateScalar op498b3424
  all_goals try rfl

def op4c01fe (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+s.regs.r15}, flags := Flags.add .q s.regs.rsi s.regs.r15 s.flags, rip := s.rip+3}

theorem op4c01fe_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩ s = op4c01fe s := by
  evaluateScalar op4c01fe
  all_goals try rfl

def op488d542410 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 16}, rip := s.rip+5}

theorem op488d542410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩ s = op488d542410 s := by
  evaluateScalar op488d542410
  all_goals try rfl

def op4c89f1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r14}, rip := s.rip+3}

theorem op4c89f1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩ s = op4c89f1 s := by
  evaluateScalar op4c89f1
  all_goals try rfl

def ope8ddfeffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-291)}

theorem ope8ddfeffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-291)) = true) :
    step ⟨.call (.rel (-291)), 5⟩ s = ope8ddfeffff s := by
  evaluateScalar ope8ddfeffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op49833e00 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r14)) (Value.trunc .q 0) s.flags, rip := s.rip+4}

theorem op49833e00_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .r14}) (.imm 0), 4⟩ s = op49833e00 s := by
  evaluateScalar op49833e00
  all_goals try rfl

def op7554 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+84) else {s with rip := s.rip+2}

theorem op7554_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 84, 2⟩ s = op7554 s := by
  evaluateScalar op7554
  all_goals try rfl

def op488b8538010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+312)}, rip := s.rip+7}

theorem op488b8538010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 312}), 7⟩ s = op488b8538010000 s := by
  evaluateScalar op488b8538010000
  all_goals try rfl

def op498b542410 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.r12+16)}, rip := s.rip+5}

theorem op498b542410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 16}), 5⟩ s = op498b542410 s := by
  evaluateScalar op498b542410
  all_goals try rfl

def op4839d0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.rdx s.flags, rip := s.rip+3}

theorem op4839d0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩ s = op4839d0 s := by
  evaluateScalar op4839d0
  all_goals try rfl

def op480f42c2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := if Cc.b.eval s.flags then s.regs.rdx else s.regs.rax}, rip := s.rip+4}

theorem op480f42c2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.cmov .b .q .rax (.reg .rdx), 4⟩ s = op480f42c2 s := by
  evaluateScalar op480f42c2
  all_goals try rfl

def op4839d8 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.rbx s.flags, rip := s.rip+3}

theorem op4839d8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .rbx), 3⟩ s = op4839d8 s := by
  evaluateScalar op4839d8
  all_goals try rfl

def op733c (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+60) else {s with rip := s.rip+2}

theorem op733c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 60, 2⟩ s = op733c s := by
  evaluateScalar op733c
  all_goals try rfl

def op4889442408 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rax, rip := s.rip+5}

theorem op4889442408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩ s = op4889442408 s := by
  evaluateScalar op4889442408
  all_goals try rfl

def op4829d0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.rdx}, flags := Flags.sub .q s.regs.rax s.regs.rdx s.flags, rip := s.rip+3}

theorem op4829d0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (.reg .rdx), 3⟩ s = op4829d0 s := by
  evaluateScalar op4829d0
  all_goals try rfl

def op4903442420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+(s.mem.readSize .q (s.regs.r12+32))}, flags := Flags.add .q s.regs.rax (s.mem.readSize .q (s.regs.r12+32)) s.flags, rip := s.rip+5}

theorem op4903442420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.mem {base := some .r12, disp := 32}), 5⟩ s = op4903442420 s := by
  evaluateScalar op4903442420
  all_goals try rfl

def op498b4608 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r14+8)}, rip := s.rip+4}

theorem op498b4608_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 8}), 4⟩ s = op498b4608 s := by
  evaluateScalar op498b4608
  all_goals try rfl

def op48890424 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+0) s.regs.rax, rip := s.rip+4}

theorem op48890424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ s = op48890424 s := by
  evaluateScalar op48890424
  all_goals try rfl

def op4c89ff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15}, rip := s.rip+3}

theorem op4c89ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ s = op4c89ff s := by
  evaluateScalar op4c89ff
  all_goals try rfl

def op4889e6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp}, rip := s.rip+3}

theorem op4889e6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ s = op4889e6 s := by
  evaluateScalar op4889e6
  all_goals try rfl

def op4c89ea (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r13}, rip := s.rip+3}

theorem op4c89ea_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩ s = op4c89ea s := by
  evaluateScalar op4c89ea
  all_goals try rfl

def ope824000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(36)}

theorem ope824000000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(36)) = true) :
    step ⟨.call (.rel 36), 5⟩ s = ope824000000 s := by
  evaluateScalar ope824000000
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opeb0f (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(15)}

theorem opeb0f_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(15)) = true) :
    step ⟨.jmp (.rel 15), 2⟩ s = opeb0f s := by
  evaluateScalar opeb0f
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op49c70603000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+0) 3, rip := s.rip+7}

theorem op49c70603000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r14}) (.imm 3), 7⟩ s = op49c70603000000 s := by
  evaluateScalar op49c70603000000
  all_goals try rfl

def op49c7460800000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+8) 0, rip := s.rip+8}

theorem op49c7460800000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 0), 8⟩ s = op49c7460800000000 s := by
  evaluateScalar op49c7460800000000
  all_goals try rfl

def op31c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = op31c0 s := by
  evaluateScalar op31c0
  all_goals try rfl

def op4883c428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+40}, flags := Flags.add .q s.regs.rsp 40 s.flags, rip := s.rip+4}

theorem op4883c428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s = op4883c428 s := by
  evaluateScalar op4883c428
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


end Quic.OnStreamFrame.X86_64
