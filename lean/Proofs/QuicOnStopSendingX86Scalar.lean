import Proofs.QuicOnStopSendingX86Decode

namespace Quic.OnStopSending.X86_64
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

def op4c8b6610 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rsi+16)}, rip := s.rip+4}

theorem op4c8b6610_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩ s = op4c8b6610 s := by
  evaluateScalar op4c8b6610
  all_goals try rfl

def ope8ddfaffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-1315)}

theorem ope8ddfaffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-1315)) = true) :
    step ⟨.call (.rel (-1315)), 5⟩ s = ope8ddfaffff s := by
  evaluateScalar ope8ddfaffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b4d08 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbp+8)}, rip := s.rip+4}

theorem op488b4d08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ s = op488b4d08 s := by
  evaluateScalar op488b4d08
  all_goals try rfl

def op4885c9 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rcx s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885c9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ s = op4885c9 s := by
  evaluateScalar op4885c9
  all_goals try rfl

def op743a (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+58) else {s with rip := s.rip+2}

theorem op743a_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 58, 2⟩ s = op743a s := by
  evaluateScalar op743a
  all_goals try rfl

def op4801d9 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+s.regs.rbx}, flags := Flags.add .q s.regs.rcx s.regs.rbx s.flags, rip := s.rip+3}

theorem op4801d9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩ s = op4801d9 s := by
  evaluateScalar op4801d9
  all_goals try rfl

def op488b5130 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rcx+48)}, rip := s.rip+4}

theorem op488b5130_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 48}), 4⟩ s = op488b5130 s := by
  evaluateScalar op488b5130
  all_goals try rfl

def opf7c200080000 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rdx &&& 2048) s.undefBit.1 s.flags, rip := s.rip+6}

theorem opf7c200080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .d (.reg .rdx) (.imm 2048), 6⟩ s = opf7c200080000 s := by
  evaluateScalar opf7c200080000
  all_goals try rfl

def op752b (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+43) else {s with rip := s.rip+2}

theorem op752b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 43, 2⟩ s = op752b s := by
  evaluateScalar op752b
  all_goals try rfl

def op4c896138 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rcx+56) s.regs.r12, rip := s.rip+4}

theorem op4c896138_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rcx, disp := 56}) (.reg .r12), 4⟩ s = op4c896138 s := by
  evaluateScalar op4c896138
  all_goals try rfl

def op4c896140 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rcx+64) s.regs.r12, rip := s.rip+4}

theorem op4c896140_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rcx, disp := 64}) (.reg .r12), 4⟩ s = op4c896140 s := by
  evaluateScalar op4c896140
  all_goals try rfl

def op4881ca000a0000 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rdx := s.regs.rdx ||| 2560}, flags := Flags.logic .q (s.regs.rdx ||| 2560) s.undefBit.1 s.flags, rip := s.rip+7}

theorem op4881ca000a0000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .or .q (.reg .rdx) (.imm 2560), 7⟩ s = op4881ca000a0000 s := by
  evaluateScalar op4881ca000a0000
  all_goals try rfl

def opf7c200400000 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rdx &&& 16384) s.undefBit.1 s.flags, rip := s.rip+6}

theorem opf7c200400000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .d (.reg .rdx) (.imm 16384), 6⟩ s = opf7c200400000 s := by
  evaluateScalar opf7c200400000
  all_goals try rfl

def op7504 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+4) else {s with rip := s.rip+2}

theorem op7504_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 4, 2⟩ s = op7504 s := by
  evaluateScalar op7504
  all_goals try rfl

def op4883ca08 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rdx := s.regs.rdx ||| 8}, flags := Flags.logic .q (s.regs.rdx ||| 8) s.undefBit.1 s.flags, rip := s.rip+4}

theorem op4883ca08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .or .q (.reg .rdx) (.imm 8), 4⟩ s = op4883ca08 s := by
  evaluateScalar op4883ca08
  all_goals try rfl

def op48895130 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rcx+48) s.regs.rdx, rip := s.rip+4}

theorem op48895130_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rcx, disp := 48}) (.reg .rdx), 4⟩ s = op48895130 s := by
  evaluateScalar op48895130
  all_goals try rfl

def op4889df (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx}, rip := s.rip+3}

theorem op4889df_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ s = op4889df s := by
  evaluateScalar op4889df
  all_goals try rfl

def op488d7508 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp + 8}, rip := s.rip+4}

theorem op488d7508_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rbp, disp := 8}, 4⟩ s = op488d7508 s := by
  evaluateScalar op488d7508
  all_goals try rfl

def ope80af6ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2550)}

theorem ope80af6ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-2550)) = true) :
    step ⟨.call (.rel (-2550)), 5⟩ s = ope80af6ffff s := by
  evaluateScalar ope80af6ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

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

end Quic.OnStopSending.X86_64
