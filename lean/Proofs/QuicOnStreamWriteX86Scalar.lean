import Proofs.QuicOnStreamWriteX86Decode

namespace Quic.OnStreamWrite.X86_64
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

def op4989f5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rsi}, rip := s.rip+3}

theorem op4989f5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩ s = op4989f5 s := by
  evaluateScalar op4989f5
  all_goals try rfl

def op48893c24 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+0) s.regs.rdi, rip := s.rip+4}

theorem op48893c24_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ s = op48893c24 s := by
  evaluateScalar op48893c24
  all_goals try rfl

def op488d7710 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rdi + 16}, rip := s.rip+4}

theorem op488d7710_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rdi, disp := 16}, 4⟩ s = op488d7710 s := by
  evaluateScalar op488d7710
  all_goals try rfl

def op4c89ef (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r13}, rip := s.rip+3}

theorem op4c89ef_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ s = op4c89ef s := by
  evaluateScalar op4c89ef
  all_goals try rfl

def op488d542408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 8}, rip := s.rip+5}

theorem op488d542408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩ s = op488d542408 s := by
  evaluateScalar op488d542408
  all_goals try rfl

def ope8de49ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-46626)}

theorem ope8de49ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-46626)) = true) :
    step ⟨.call (.rel (-46626)), 5⟩ s = ope8de49ffff s := by
  evaluateScalar ope8de49ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b442408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5}

theorem op488b442408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op488b442408 s := by
  evaluateScalar op488b442408
  all_goals try rfl

def op4885c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags, rip := s.rip+3}

theorem op4885c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = op4885c0 s := by
  evaluateScalar op4885c0
  all_goals try rfl

def op0f84e5000000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+229) else {s with rip := s.rip+6}

theorem op0f84e5000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 229, 6⟩ s = op0f84e5000000 s := by
  evaluateScalar op0f84e5000000
  all_goals try rfl

def op498d6c0500 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.r13 + s.regs.rax}, rip := s.rip+5}

theorem op498d6c0500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rbp {base := some .r13, index := some .rax}, 5⟩ s = op498d6c0500 s := by
  evaluateScalar op498d6c0500
  all_goals try rfl

def op48f7453010080000 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rbp+48)) &&& 2064) s.undefBit.1 s.flags, rip := s.rip+8}

theorem op48f7453010080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 2064), 8⟩ s = op48f7453010080000 s := by
  evaluateScalar op48f7453010080000
  all_goals try rfl

def op0f85d2000000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+210) else {s with rip := s.rip+6}

theorem op0f85d2000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 210, 6⟩ s = op0f85d2000000 s := by
  evaluateScalar op0f85d2000000
  all_goals try rfl

def op488b0c24 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+0)}, rip := s.rip+4}

theorem op488b0c24_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ s = op488b0c24 s := by
  evaluateScalar op488b0c24
  all_goals try rfl

def op488b4118 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rcx+24)}, rip := s.rip+4}

theorem op488b4118_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 24}), 4⟩ s = op488b4118 s := by
  evaluateScalar op488b4118
  all_goals try rfl

def op4889c3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rax}, rip := s.rip+3}

theorem op4889c3_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbx) (.reg .rax), 3⟩ s = op4889c3 s := by
  evaluateScalar op4889c3
  all_goals try rfl

def op0f84be000000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+190) else {s with rip := s.rip+6}

theorem op0f84be000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 190, 6⟩ s = op0f84be000000 s := by
  evaluateScalar op0f84be000000
  all_goals try rfl

def op488b4d60 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbp+96)}, rip := s.rip+4}

theorem op488b4d60_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 96}), 4⟩ s = op488b4d60 s := by
  evaluateScalar op488b4d60
  all_goals try rfl

def op48baffffffffffffff3f (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 4611686018427387903}, rip := s.rip+10}

theorem op48baffffffffffffff3f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.imm 4611686018427387903), 10⟩ s = op48baffffffffffffff3f s := by
  evaluateScalar op48baffffffffffffff3f
  all_goals try rfl

def op4829ca (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rdx-s.regs.rcx}, flags := Flags.sub .q s.regs.rdx s.regs.rcx s.flags, rip := s.rip+3}

theorem op4829ca_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩ s = op4829ca s := by
  evaluateScalar op4829ca
  all_goals try rfl

def op4839d0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.rdx s.flags, rip := s.rip+3}

theorem op4839d0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩ s = op4839d0 s := by
  evaluateScalar op4839d0
  all_goals try rfl

def op0f878c000000 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+140) else {s with rip := s.rip+6}

theorem op0f878c000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 140, 6⟩ s = op0f878c000000 s := by
  evaluateScalar op0f878c000000
  all_goals try rfl

def op482b4d58 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-(s.mem.readSize .q (s.regs.rbp+88))}, flags := Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rbp+88)) s.flags, rip := s.rip+4}

theorem op482b4d58_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rbp, disp := 88}), 4⟩ s = op482b4d58 s := by
  evaluateScalar op482b4d58
  all_goals try rfl

def op4801c1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+s.regs.rax}, flags := Flags.add .q s.regs.rcx s.regs.rax s.flags, rip := s.rip+3}

theorem op4801c1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.reg .rax), 3⟩ s = op4801c1 s := by
  evaluateScalar op4801c1
  all_goals try rfl

def op498b9590000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.r13+144)}, rip := s.rip+7}

theorem op498b9590000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .r13, disp := 144}), 7⟩ s = op498b9590000000 s := by
  evaluateScalar op498b9590000000
  all_goals try rfl

def op4839d1 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.rdx s.flags, rip := s.rip+3}

theorem op4839d1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩ s = op4839d1 s := by
  evaluateScalar op4839d1
  all_goals try rfl

def op7779 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+2+121) else {s with rip := s.rip+2}

theorem op7779_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 121, 2⟩ s = op7779 s := by
  evaluateScalar op7779
  all_goals try rfl

def op488d7810 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax + 16}, rip := s.rip+4}

theorem op488d7810_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rax, disp := 16}, 4⟩ s = op488d7810 s := by
  evaluateScalar op488d7810
  all_goals try rfl

def op48897c2410 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rdi, rip := s.rip+5}

theorem op48897c2410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdi), 5⟩ s = op48897c2410 s := by
  evaluateScalar op48897c2410
  all_goals try rfl

def op488d742410 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 16}, rip := s.rip+5}

theorem op488d742410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩ s = op488d742410 s := by
  evaluateScalar op488d742410
  all_goals try rfl

def op488d542418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 24}, rip := s.rip+5}

theorem op488d542418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩ s = op488d542418 s := by
  evaluateScalar op488d542418
  all_goals try rfl

def ope8b144ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-47951)}

theorem ope8b144ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-47951)) = true) :
    step ⟨.call (.rel (-47951)), 5⟩ s = ope8b144ffff s := by
  evaluateScalar ope8b144ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b442418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+24)}, rip := s.rip+5}

theorem op488b442418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ s = op488b442418 s := by
  evaluateScalar op488b442418
  all_goals try rfl

def op7454 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+84) else {s with rip := s.rip+2}

theorem op7454_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 84, 2⟩ s = op7454 s := by
  evaluateScalar op7454
  all_goals try rfl

def op4989c4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rax}, rip := s.rip+3}

theorem op4989c4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩ s = op4989c4 s := by
  evaluateScalar op4989c4
  all_goals try rfl

def op4b8d442500 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13 + s.regs.r12}, rip := s.rip+5}

theorem op4b8d442500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rax {base := some .r13, index := some .r12}, 5⟩ s = op4b8d442500 s := by
  evaluateScalar op4b8d442500
  all_goals try rfl

def op48c70000000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+0) 0, rip := s.rip+7}

theorem op48c70000000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rax}) (.imm 0), 7⟩ s = op48c70000000000 s := by
  evaluateScalar op48c70000000000
  all_goals try rfl

def op48895808 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+8) s.regs.rbx, rip := s.rip+4}

theorem op48895808_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rbx), 4⟩ s = op48895808 s := by
  evaluateScalar op48895808
  all_goals try rfl

def op488b3424 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rsp+0)}, rip := s.rip+4}

theorem op488b3424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩ s = op488b3424 s := by
  evaluateScalar op488b3424
  all_goals try rfl

def op4883c620 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+32}, flags := Flags.add .q s.regs.rsi 32 s.flags, rip := s.rip+4}

theorem op4883c620_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsi) (.imm 32), 4⟩ s = op4883c620 s := by
  evaluateScalar op4883c620
  all_goals try rfl

def op48895c2410 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rbx, rip := s.rip+5}

theorem op48895c2410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rbx), 5⟩ s = op48895c2410 s := by
  evaluateScalar op48895c2410
  all_goals try rfl

def op488d542410 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 16}, rip := s.rip+5}

theorem op488d542410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩ s = op488d542410 s := by
  evaluateScalar op488d542410
  all_goals try rfl

def ope80944ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-48119)}

theorem ope80944ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-48119)) = true) :
    step ⟨.call (.rel (-48119)), 5⟩ s = ope80944ffff s := by
  evaluateScalar ope80944ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b4550 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+80)}, rip := s.rip+4}

theorem op488b4550_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 80}), 4⟩ s = op488b4550 s := by
  evaluateScalar op488b4550
  all_goals try rfl

def op7407 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+7) else {s with rip := s.rip+2}

theorem op7407_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 7, 2⟩ s = op7407 s := by
  evaluateScalar op7407
  all_goals try rfl

def op4d89640500 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+s.regs.rax+0) s.regs.r12, rip := s.rip+5}

theorem op4d89640500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13, index := some .rax}) (.reg .r12), 5⟩ s = op4d89640500 s := by
  evaluateScalar op4d89640500
  all_goals try rfl

def opeb0c (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(12)}

theorem opeb0c_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(12)) = true) :
    step ⟨.jmp (.rel 12), 2⟩ s = opeb0c s := by
  evaluateScalar opeb0c
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4c896548 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+72) s.regs.r12, rip := s.rip+4}

theorem op4c896548_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbp, disp := 72}) (.reg .r12), 4⟩ s = op4c896548 s := by
  evaluateScalar op4c896548
  all_goals try rfl

def op488b4560 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+96)}, rip := s.rip+4}

theorem op488b4560_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 96}), 4⟩ s = op488b4560 s := by
  evaluateScalar op488b4560
  all_goals try rfl

def op48894558 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+88) s.regs.rax, rip := s.rip+4}

theorem op48894558_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbp, disp := 88}) (.reg .rax), 4⟩ s = op48894558 s := by
  evaluateScalar op48894558
  all_goals try rfl

def op4c896550 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+80) s.regs.r12, rip := s.rip+4}

theorem op4c896550_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbp, disp := 80}) (.reg .r12), 4⟩ s = op4c896550 s := by
  evaluateScalar op4c896550
  all_goals try rfl

def op48015d60 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+96) ((s.mem.readSize .q (s.regs.rbp+96))+s.regs.rbx), flags := Flags.add .q (s.mem.readSize .q (s.regs.rbp+96)) s.regs.rbx s.flags, rip := s.rip+4}

theorem op48015d60_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.mem {base := some .rbp, disp := 96}) (.reg .rbx), 4⟩ s = op48015d60 s := by
  evaluateScalar op48015d60
  all_goals try rfl

def opeb18 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(24)}

theorem opeb18_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(24)) = true) :
    step ⟨.jmp (.rel 24), 2⟩ s = opeb18 s := by
  evaluateScalar opeb18
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48c7042400000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+0) 0, rip := s.rip+8}

theorem op48c7042400000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.imm 0), 8⟩ s = op48c7042400000000 s := by
  evaluateScalar op48c7042400000000
  all_goals try rfl

def op488d742408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 8}, rip := s.rip+5}

theorem op488d742408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩ s = op488d742408 s := by
  evaluateScalar op488d742408
  all_goals try rfl

def op4889e2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp}, rip := s.rip+3}

theorem op4889e2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩ s = op4889e2 s := by
  evaluateScalar op4889e2
  all_goals try rfl

def ope89b000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(155)}

theorem ope89b000000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(155)) = true) :
    step ⟨.call (.rel 155), 5⟩ s = ope89b000000 s := by
  evaluateScalar ope89b000000
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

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

end Quic.OnStreamWrite.X86_64
