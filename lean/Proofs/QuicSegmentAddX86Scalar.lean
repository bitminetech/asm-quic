import Proofs.QuicSegmentAddX86Decode

namespace Quic.SegmentAdd.X86_64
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

def op4883ec38 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-56}, flags := Flags.sub .q s.regs.rsp 56 s.flags, rip := s.rip+4}

theorem op4883ec38_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ s = op4883ec38 s := by
  evaluateScalar op4883ec38
  all_goals try rfl

def op4989ff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r15 := s.regs.rdi}, rip := s.rip+3}

theorem op4989ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ s = op4989ff s := by
  evaluateScalar op4989ff
  all_goals try rfl

def op4889cb (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rcx}, rip := s.rip+3}

theorem op4889cb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbx) (.reg .rcx), 3⟩ s = op4889cb s := by
  evaluateScalar op4889cb
  all_goals try rfl

def op488b2e (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.mem.readSize .q (s.regs.rsi+0)}, rip := s.rip+3}

theorem op488b2e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩ s = op488b2e s := by
  evaluateScalar op488b2e
  all_goals try rfl

def op4c8b6608 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rsi+8)}, rip := s.rip+4}

theorem op4c8b6608_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 8}), 4⟩ s = op4c8b6608 s := by
  evaluateScalar op4c8b6608
  all_goals try rfl

def op4c8b7610 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r14 := s.mem.readSize .q (s.regs.rsi+16)}, rip := s.rip+4}

theorem op4c8b7610_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r14) (.mem {base := some .rsi, disp := 16}), 4⟩ s = op4c8b7610 s := by
  evaluateScalar op4c8b7610
  all_goals try rfl

def op4c8b6e18 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rsi+24)}, rip := s.rip+4}

theorem op4c8b6e18_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 24}), 4⟩ s = op4c8b6e18 s := by
  evaluateScalar op4c8b6e18
  all_goals try rfl

def op4901d5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.r13+s.regs.rdx}, flags := Flags.add .q s.regs.r13 s.regs.rdx s.flags, rip := s.rip+3}

theorem op4901d5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r13) (.reg .rdx), 3⟩ s = op4901d5 s := by
  evaluateScalar op4901d5
  all_goals try rfl

def op4c01fd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+s.regs.r15}, flags := Flags.add .q s.regs.rbp s.regs.r15 s.flags, rip := s.rip+3}

theorem op4c01fd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩ s = op4c01fd s := by
  evaluateScalar op4c01fd
  all_goals try rfl

def op4881c530010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+304}, flags := Flags.add .q s.regs.rbp 304 s.flags, rip := s.rip+7}

theorem op4881c530010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.imm 304), 7⟩ s = op4881c530010000 s := by
  evaluateScalar op4881c530010000
  all_goals try rfl

def op4d39f4 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 s.regs.r14 s.flags, rip := s.rip+3}

theorem op4d39f4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r12) (.reg .r14), 3⟩ s = op4d39f4 s := by
  evaluateScalar op4d39f4
  all_goals try rfl

def op0f83c5000000 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+197) else {s with rip := s.rip+6}

theorem op0f83c5000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 197, 6⟩ s = op0f83c5000000 s := by
  evaluateScalar op0f83c5000000
  all_goals try rfl

def op488b4d00 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbp+0)}, rip := s.rip+4}

theorem op488b4d00_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp}), 4⟩ s = op488b4d00 s := by
  evaluateScalar op488b4d00
  all_goals try rfl

def op48894c2410 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rcx, rip := s.rip+5}

theorem op48894c2410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩ s = op48894c2410 s := by
  evaluateScalar op48894c2410
  all_goals try rfl

def op4885c9 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rcx s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885c9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ s = op4885c9 s := by
  evaluateScalar op4885c9
  all_goals try rfl

def op7433 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+51) else {s with rip := s.rip+2}

theorem op7433_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 51, 2⟩ s = op7433 s := by
  evaluateScalar op7433
  all_goals try rfl

def op498d040f (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r15 + s.regs.rcx}, rip := s.rip+4}

theorem op498d040f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rax {base := some .r15, index := some .rcx}, 4⟩ s = op498d040f s := by
  evaluateScalar op498d040f
  all_goals try rfl

def op488b5008 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rax+8)}, rip := s.rip+4}

theorem op488b5008_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := 8}), 4⟩ s = op488b5008 s := by
  evaluateScalar op488b5008
  all_goals try rfl

def op4c8b4010 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rax+16)}, rip := s.rip+4}

theorem op4c8b4010_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r8) (.mem {base := some .rax, disp := 16}), 4⟩ s = op4c8b4010 s := by
  evaluateScalar op4c8b4010
  all_goals try rfl

def op4901d0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.r8+s.regs.rdx}, flags := Flags.add .q s.regs.r8 s.regs.rdx s.flags, rip := s.rip+3}

theorem op4901d0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r8) (.reg .rdx), 3⟩ s = op4901d0 s := by
  evaluateScalar op4901d0
  all_goals try rfl

def op4d39c4 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 s.regs.r8 s.flags, rip := s.rip+3}

theorem op4d39c4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r12) (.reg .r8), 3⟩ s = op4d39c4 s := by
  evaluateScalar op4d39c4
  all_goals try rfl

def op731a (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+26) else {s with rip := s.rip+2}

theorem op731a_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 26, 2⟩ s = op731a s := by
  evaluateScalar op731a
  all_goals try rfl

def op4939d4 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 s.regs.rdx s.flags, rip := s.rip+3}

theorem op4939d4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r12) (.reg .rdx), 3⟩ s = op4939d4 s := by
  evaluateScalar op4939d4
  all_goals try rfl

def op721d (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+29) else {s with rip := s.rip+2}

theorem op721d_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b 29, 2⟩ s = op721d s := by
  evaluateScalar op721d
  all_goals try rfl

def op4d39f0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 s.regs.r14 s.flags, rip := s.rip+3}

theorem op4d39f0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r8) (.reg .r14), 3⟩ s = op4d39f0 s := by
  evaluateScalar op4d39f0
  all_goals try rfl

def op0f8395000000 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+149) else {s with rip := s.rip+6}

theorem op0f8395000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 149, 6⟩ s = op0f8395000000 s := by
  evaluateScalar op0f8395000000
  all_goals try rfl

def op4c89c1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r8}, rip := s.rip+3}

theorem op4c89c1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩ s = op4c89c1 s := by
  evaluateScalar op4c89c1
  all_goals try rfl

def op4c29e1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.r12}, flags := Flags.sub .q s.regs.rcx s.regs.r12 s.flags, rip := s.rip+3}

theorem op4c29e1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rcx) (.reg .r12), 3⟩ s = op4c29e1 s := by
  evaluateScalar op4c29e1
  all_goals try rfl

def op4901cd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.r13+s.regs.rcx}, flags := Flags.add .q s.regs.r13 s.regs.rcx s.flags, rip := s.rip+3}

theorem op4901cd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r13) (.reg .rcx), 3⟩ s = op4901cd s := by
  evaluateScalar op4901cd
  all_goals try rfl

def op4d89c4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r8}, rip := s.rip+3}

theorem op4d89c4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.reg .r8), 3⟩ s = op4d89c4 s := by
  evaluateScalar op4d89c4
  all_goals try rfl

def op4889c5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rax}, rip := s.rip+3}

theorem op4889c5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩ s = op4889c5 s := by
  evaluateScalar op4889c5
  all_goals try rfl

def opebb6 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(-74)}

theorem opebb6_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(-74)) = true) :
    step ⟨.jmp (.rel (-74)), 2⟩ s = opebb6 s := by
  evaluateScalar opebb6
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4c89f2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r14}, rip := s.rip+3}

theorem op4c89f2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩ s = op4c89f2 s := by
  evaluateScalar op4c89f2
  all_goals try rfl

def op4c39f2 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx s.regs.r14 s.flags, rip := s.rip+3}

theorem op4c39f2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.reg .r14), 3⟩ s = op4c39f2 s := by
  evaluateScalar op4c39f2
  all_goals try rfl

def op490f47d6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := if Cc.a.eval s.flags then s.regs.r14 else s.regs.rdx}, rip := s.rip+4}

theorem op490f47d6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.cmov .a .q .rdx (.reg .r14), 4⟩ s = op490f47d6 s := by
  evaluateScalar op490f47d6
  all_goals try rfl

def op4889542418 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.rdx, rip := s.rip+5}

theorem op4889542418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩ s = op4889542418 s := by
  evaluateScalar op4889542418
  all_goals try rfl

def op4c29e2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rdx-s.regs.r12}, flags := Flags.sub .q s.regs.rdx s.regs.r12 s.flags, rip := s.rip+3}

theorem op4c29e2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rdx) (.reg .r12), 3⟩ s = op4c29e2 s := by
  evaluateScalar op4c29e2
  all_goals try rfl

def op488d7a18 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdx + 24}, rip := s.rip+4}

theorem op488d7a18_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rdx, disp := 24}, 4⟩ s = op488d7a18 s := by
  evaluateScalar op488d7a18
  all_goals try rfl

def op48897c2420 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rdi, rip := s.rip+5}

theorem op48897c2420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ s = op48897c2420 s := by
  evaluateScalar op48897c2420
  all_goals try rfl

def op4c89ff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15}, rip := s.rip+3}

theorem op4c89ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ s = op4c89ff s := by
  evaluateScalar op4c89ff
  all_goals try rfl

def op488d742420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 32}, rip := s.rip+5}

theorem op488d742420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ s = op488d742420 s := by
  evaluateScalar op488d742420
  all_goals try rfl

def op488d542428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 40}, rip := s.rip+5}

theorem op488d542428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ s = op488d542428 s := by
  evaluateScalar op488d542428
  all_goals try rfl

def ope8493bffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50359)}

theorem ope8493bffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-50359)) = true) :
    step ⟨.call (.rel (-50359)), 5⟩ s = ope8493bffff s := by
  evaluateScalar ope8493bffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b442428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5}

theorem op488b442428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ s = op488b442428 s := by
  evaluateScalar op488b442428
  all_goals try rfl

def op4885c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = op4885c0 s := by
  evaluateScalar op4885c0
  all_goals try rfl

def op7446 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+70) else {s with rip := s.rip+2}

theorem op7446_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 70, 2⟩ s = op7446 s := by
  evaluateScalar op7446
  all_goals try rfl

def op498d0c07 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r15 + s.regs.rax}, rip := s.rip+4}

theorem op498d0c07_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rcx {base := some .r15, index := some .rax}, 4⟩ s = op498d0c07 s := by
  evaluateScalar op498d0c07
  all_goals try rfl

def op488b542410 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+16)}, rip := s.rip+5}

theorem op488b542410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ s = op488b542410 s := by
  evaluateScalar op488b542410
  all_goals try rfl

def op488911 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rcx+0) s.regs.rdx, rip := s.rip+3}

theorem op488911_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rcx}) (.reg .rdx), 3⟩ s = op488911 s := by
  evaluateScalar op488911
  all_goals try rfl

def op4c896108 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rcx+8) s.regs.r12, rip := s.rip+4}

theorem op4c896108_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rcx, disp := 8}) (.reg .r12), 4⟩ s = op4c896108 s := by
  evaluateScalar op4c896108
  all_goals try rfl

def op488b542418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+24)}, rip := s.rip+5}

theorem op488b542418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩ s = op488b542418 s := by
  evaluateScalar op488b542418
  all_goals try rfl

def op48895110 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rcx+16) s.regs.rdx, rip := s.rip+4}

theorem op48895110_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rcx, disp := 16}) (.reg .rdx), 4⟩ s = op48895110 s := by
  evaluateScalar op48895110
  all_goals try rfl

def op48894500 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+0) s.regs.rax, rip := s.rip+4}

theorem op48894500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbp}) (.reg .rax), 4⟩ s = op48894500 s := by
  evaluateScalar op48894500
  all_goals try rfl

def op4889cd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rcx}, rip := s.rip+3}

theorem op4889cd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.reg .rcx), 3⟩ s = op4889cd s := by
  evaluateScalar op4889cd
  all_goals try rfl

def op4883c118 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+24}, flags := Flags.add .q s.regs.rcx 24 s.flags, rip := s.rip+4}

theorem op4883c118_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.imm 24), 4⟩ s = op4883c118 s := by
  evaluateScalar op4883c118
  all_goals try rfl

def op490fb64500 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .b (s.mem.readSize .b (s.regs.r13))}, rip := s.rip+5}

theorem op490fb64500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .rax (.mem {base := some .r13}), 5⟩ s = op490fb64500 s := by
  evaluateScalar op490fb64500
  all_goals try rfl

def op8801 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rcx) (Value.trunc .b s.regs.rax), rip := s.rip+2}

theorem op8801_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩ s = op8801 s := by
  evaluateScalar op8801
  all_goals try rfl

def op4983c501 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.r13+1}, flags := Flags.add .q s.regs.r13 1 s.flags, rip := s.rip+4}

theorem op4983c501_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r13) (.imm 1), 4⟩ s = op4983c501 s := by
  evaluateScalar op4983c501
  all_goals try rfl

def op4883c101 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+1}, flags := Flags.add .q s.regs.rcx 1 s.flags, rip := s.rip+4}

theorem op4883c101_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ s = op4883c101 s := by
  evaluateScalar op4883c101
  all_goals try rfl

def op4883ea01 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rdx-1}, flags := Flags.sub .q s.regs.rdx 1 s.flags, rip := s.rip+4}

theorem op4883ea01_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rdx) (.imm 1), 4⟩ s = op4883ea01 s := by
  evaluateScalar op4883ea01
  all_goals try rfl

def op75eb (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+(-21)) else {s with rip := s.rip+2}

theorem op75eb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne (-21), 2⟩ s = op75eb s := by
  evaluateScalar op75eb
  all_goals try rfl

def op4c8b642418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rsp+24)}, rip := s.rip+5}

theorem op4c8b642418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 24}), 5⟩ s = op4c8b642418 s := by
  evaluateScalar op4c8b642418
  all_goals try rfl

def ope939ffffff (s : Cpu) : Cpu :=
  {s with rip := s.rip+5+(-199)}

theorem ope939ffffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-199)) = true) :
    step ⟨.jmp (.rel (-199)), 5⟩ s = ope939ffffff s := by
  evaluateScalar ope939ffffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opb801000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 1}, rip := s.rip+5}

theorem opb801000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ s = opb801000000 s := by
  evaluateScalar opb801000000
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

def op488903 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+0) s.regs.rax, rip := s.rip+3}

theorem op488903_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩ s = op488903 s := by
  evaluateScalar op488903
  all_goals try rfl

def op4883c438 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+56}, flags := Flags.add .q s.regs.rsp 56 s.flags, rip := s.rip+4}

theorem op4883c438_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ s = op4883c438 s := by
  evaluateScalar op4883c438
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

end Quic.SegmentAdd.X86_64
