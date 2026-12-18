import Proofs.QuicFrameCloseX86Decode

namespace Quic.FrameClose.X86_64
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

def op4883ec28 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-40}, flags := Flags.sub .q s.regs.rsp 40 s.flags, rip := s.rip+4}

theorem op4883ec28_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ s = op4883ec28 s := by
  evaluateScalar op4883ec28
  all_goals try rfl

def op4889d3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rdx}, rip := s.rip+3}

theorem op4889d3_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbx) (.reg .rdx), 3⟩ s = op4889d3 s := by
  evaluateScalar op4889d3
  all_goals try rfl

def op4889cd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rcx}, rip := s.rip+3}

theorem op4889cd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.reg .rcx), 3⟩ s = op4889cd s := by
  evaluateScalar op4889cd
  all_goals try rfl

def op4989f4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rsi}, rip := s.rip+3}

theorem op4989f4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩ s = op4989f4 s := by
  evaluateScalar op4989f4
  all_goals try rfl

def op4889e2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp}, rip := s.rip+3}

theorem op4889e2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩ s = op4889e2 s := by
  evaluateScalar op4889e2
  all_goals try rfl

def ope8b5f9ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-1611)}

theorem ope8b5f9ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-1611)) = true) :
    step ⟨.call (.rel (-1611)), 5⟩ s = ope8b5f9ffff s := by
  evaluateScalar ope8b5f9ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4885c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = op4885c0 s := by
  evaluateScalar op4885c0
  all_goals try rfl

def op753b (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+59) else {s with rip := s.rip+2}

theorem op753b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 59, 2⟩ s = op753b s := by
  evaluateScalar op753b
  all_goals try rfl

def op498b442408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r12+8)}, rip := s.rip+5}

theorem op498b442408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 8}), 5⟩ s = op498b442408 s := by
  evaluateScalar op498b442408
  all_goals try rfl

def op482b442418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-(s.mem.readSize .q (s.regs.rsp+24))}, flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+24)) s.flags, rip := s.rip+5}

theorem op482b442418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ s = op482b442418 s := by
  evaluateScalar op482b442418
  all_goals try rfl

def op483b442410 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+16)) s.flags, rip := s.rip+5}

theorem op483b442410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩ s = op483b442410 s := by
  evaluateScalar op483b442410
  all_goals try rfl

def op7225 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+37) else {s with rip := s.rip+2}

theorem op7225_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b 37, 2⟩ s = op7225 s := by
  evaluateScalar op7225
  all_goals try rfl

def op48c7435802000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+88) 2, rip := s.rip+8}

theorem op48c7435802000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbx, disp := 88}) (.imm 2), 8⟩ s = op48c7435802000000 s := by
  evaluateScalar op48c7435802000000
  all_goals try rfl

def op4889df (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx}, rip := s.rip+3}

theorem op4889df_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ s = op4889df s := by
  evaluateScalar op4889df
  all_goals try rfl

def op4889ee (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp}, rip := s.rip+3}

theorem op4889ee_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ s = op4889ee s := by
  evaluateScalar op4889ee
  all_goals try rfl

def op49837c24101c (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r12+16)) 28 s.flags, rip := s.rip+6}

theorem op49837c24101c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .r12, disp := 16}) (.imm 28), 6⟩ s = op49837c24101c s := by
  evaluateScalar op49837c24101c
  all_goals try rfl

def op7405 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+5) else {s with rip := s.rip+2}

theorem op7405_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 5, 2⟩ s = op7405 s := by
  evaluateScalar op7405
  all_goals try rfl

def op488d542408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 8}, rip := s.rip+5}

theorem op488d542408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩ s = op488d542408 s := by
  evaluateScalar op488d542408
  all_goals try rfl

def ope8ecacffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-21268)}

theorem ope8ecacffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-21268)) = true) :
    step ⟨.call (.rel (-21268)), 5⟩ s = ope8ecacffff s := by
  evaluateScalar ope8ecacffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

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

def op4883c428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+40}, flags := Flags.add .q s.regs.rsp 40 s.flags, rip := s.rip+4}

theorem op4883c428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s = op4883c428 s := by
  evaluateScalar op4883c428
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

end Quic.FrameClose.X86_64
