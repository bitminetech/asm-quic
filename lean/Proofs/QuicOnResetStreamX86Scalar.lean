import Proofs.QuicOnResetStreamX86Decode

namespace Quic.OnResetStream.X86_64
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

def op4989f4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rsi}, rip := s.rip+3}

theorem op4989f4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩ s = op4989f4 s := by
  evaluateScalar op4989f4
  all_goals try rfl

def ope8aefbffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-1106)}

theorem ope8aefbffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-1106)) = true) :
    step ⟨.call (.rel (-1106)), 5⟩ s = ope8aefbffff s := by
  evaluateScalar ope8aefbffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b7d08 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rbp+8)}, rip := s.rip+4}

theorem op488b7d08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 8}), 4⟩ s = op488b7d08 s := by
  evaluateScalar op488b7d08
  all_goals try rfl

def op4885ff (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rdi s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩ s = op4885ff s := by
  evaluateScalar op4885ff
  all_goals try rfl

def op747a (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+122) else {s with rip := s.rip+2}

theorem op747a_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 122, 2⟩ s = op747a s := by
  evaluateScalar op747a
  all_goals try rfl

def op4801df (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+s.regs.rbx}, flags := Flags.add .q s.regs.rdi s.regs.rbx s.flags, rip := s.rip+3}

theorem op4801df_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩ s = op4801df s := by
  evaluateScalar op4801df
  all_goals try rfl

def op48f7473000010000 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rdi+48)) &&& 256) s.undefBit.1 s.flags, rip := s.rip+8}

theorem op48f7473000010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.mem {base := some .rdi, disp := 48}) (.imm 256), 8⟩ s = op48f7473000010000 s := by
  evaluateScalar op48f7473000010000
  all_goals try rfl

def op756d (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+109) else {s with rip := s.rip+2}

theorem op756d_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 109, 2⟩ s = op756d s := by
  evaluateScalar op756d
  all_goals try rfl

def op498b3424 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.r12+0)}, rip := s.rip+4}

theorem op498b3424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem {base := some .r12}), 4⟩ s = op498b3424 s := by
  evaluateScalar op498b3424
  all_goals try rfl

def op4801de (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+s.regs.rbx}, flags := Flags.add .q s.regs.rsi s.regs.rbx s.flags, rip := s.rip+3}

theorem op4801de_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsi) (.reg .rbx), 3⟩ s = op4801de s := by
  evaluateScalar op4801de
  all_goals try rfl

def op498d542418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r12 + 24}, rip := s.rip+5}

theorem op498d542418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .r12, disp := 24}, 5⟩ s = op498d542418 s := by
  evaluateScalar op498d542418
  all_goals try rfl

def op4889e9 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rbp}, rip := s.rip+3}

theorem op4889e9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩ s = op4889e9 s := by
  evaluateScalar op4889e9
  all_goals try rfl

def ope8b4fcffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-844)}

theorem ope8b4fcffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-844)) = true) :
    step ⟨.call (.rel (-844)), 5⟩ s = ope8b4fcffff s := by
  evaluateScalar ope8b4fcffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48837d0000 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q s.regs.rbp) 0 s.flags, rip := s.rip+5}

theorem op48837d0000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 0), 5⟩ s = op48837d0000 s := by
  evaluateScalar op48837d0000
  all_goals try rfl

def op7552 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+82) else {s with rip := s.rip+2}

theorem op7552_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 82, 2⟩ s = op7552 s := by
  evaluateScalar op7552
  all_goals try rfl

def op498b4c2410 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r12+16)}, rip := s.rip+5}

theorem op498b4c2410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 16}), 5⟩ s = op498b4c2410 s := by
  evaluateScalar op498b4c2410
  all_goals try rfl

def op48894f38 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+56) s.regs.rcx, rip := s.rip+4}

theorem op48894f38_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := 56}) (.reg .rcx), 4⟩ s = op48894f38 s := by
  evaluateScalar op48894f38
  all_goals try rfl

def op498b442418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r12+24)}, rip := s.rip+5}

theorem op498b442418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 24}), 5⟩ s = op498b442418 s := by
  evaluateScalar op498b442418
  all_goals try rfl

def op4889c1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rax}, rip := s.rip+3}

theorem op4889c1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩ s = op4889c1 s := by
  evaluateScalar op4889c1
  all_goals try rfl

def op482b8f38010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-(s.mem.readSize .q (s.regs.rdi+312))}, flags := Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rdi+312)) s.flags, rip := s.rip+7}

theorem op482b8f38010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rdi, disp := 312}), 7⟩ s = op482b8f38010000 s := by
  evaluateScalar op482b8f38010000
  all_goals try rfl

def op48018e60080000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsi+2144) ((s.mem.readSize .q (s.regs.rsi+2144))+s.regs.rcx), flags := Flags.add .q (s.mem.readSize .q (s.regs.rsi+2144)) s.regs.rcx s.flags, rip := s.rip+7}

theorem op48018e60080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.mem {base := some .rsi, disp := 2144}) (.reg .rcx), 7⟩ s = op48018e60080000 s := by
  evaluateScalar op48018e60080000
  all_goals try rfl

def op48898738010000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+312) s.regs.rax, rip := s.rip+7}

theorem op48898738010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := 312}) (.reg .rax), 7⟩ s = op48898738010000 s := by
  evaluateScalar op48898738010000
  all_goals try rfl

def op488b4730 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rdi+48)}, rip := s.rip+4}

theorem op488b4730_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}), 4⟩ s = op488b4730 s := by
  evaluateScalar op488b4730
  all_goals try rfl

def op480d08010000 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := s.regs.rax ||| 264}, flags := Flags.logic .q (s.regs.rax ||| 264) s.undefBit.1 s.flags, rip := s.rip+6}

theorem op480d08010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .or .q (.reg .rax) (.imm 264), 6⟩ s = op480d08010000 s := by
  evaluateScalar op480d08010000
  all_goals try rfl

def op4883e0fb (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := (s.regs.rax &&& (-5#64))}, flags := Flags.logic .q (s.regs.rax &&& (-5#64)) s.undefBit.1 s.flags, rip := s.rip+4}

theorem op4883e0fb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .and .q (.reg .rax) (.imm (-5)), 4⟩ s = op4883e0fb s := by
  evaluateScalar op4883e0fb
  all_goals try rfl

def op48894730 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi+48) s.regs.rax, rip := s.rip+4}

theorem op48894730_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax), 4⟩ s = op48894730 s := by
  evaluateScalar op48894730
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

def ope81bf7ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2277)}

theorem ope81bf7ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-2277)) = true) :
    step ⟨.call (.rel (-2277)), 5⟩ s = ope81bf7ffff s := by
  evaluateScalar ope81bf7ffff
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

end Quic.OnResetStream.X86_64
