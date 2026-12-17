import Proofs.QuicConnFreeX86Decode

namespace Quic.ConnFree.X86_64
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

def op4883ec48 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-72}, flags := Flags.sub .q s.regs.rsp 72 s.flags, rip := s.rip+4}

theorem op4883ec48_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ s = op4883ec48 s := by
  evaluateScalar op4883ec48
  all_goals try rfl

def op4989ff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r15 := s.regs.rdi}, rip := s.rip+3}

theorem op4989ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ s = op4989ff s := by
  evaluateScalar op4989ff
  all_goals try rfl

def op488b1e (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.mem.readSize .q (s.regs.rsi+0)}, rip := s.rip+3}

theorem op488b1e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩ s = op488b1e s := by
  evaluateScalar op488b1e
  all_goals try rfl

def op4c01fb (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rbx+s.regs.r15}, flags := Flags.add .q s.regs.rbx s.regs.r15 s.flags, rip := s.rip+3}

theorem op4c01fb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩ s = op4c01fb s := by
  evaluateScalar op4c01fb
  all_goals try rfl

def op488bbbf0070000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rbx+2032)}, rip := s.rip+7}

theorem op488bbbf0070000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx, disp := 2032}), 7⟩ s = op488bbbf0070000 s := by
  evaluateScalar op488bbbf0070000
  all_goals try rfl

def op48897c2430 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdi, rip := s.rip+5}

theorem op48897c2430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ s = op48897c2430 s := by
  evaluateScalar op48897c2430
  all_goals try rfl

def op488d742430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 48}, rip := s.rip+5}

theorem op488d742430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ s = op488d742430 s := by
  evaluateScalar op488d742430
  all_goals try rfl

def op4c89ff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15}, rip := s.rip+3}

theorem op4c89ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ s = op4c89ff s := by
  evaluateScalar op4c89ff
  all_goals try rfl

def ope8e065ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-39456)}

theorem ope8e065ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-39456)) = true) :
    step ⟨.call (.rel (-39456)), 5⟩ s = ope8e065ffff s := by
  evaluateScalar ope8e065ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4c8bab90080000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rbx+2192)}, rip := s.rip+7}

theorem op4c8bab90080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, disp := 2192}), 7⟩ s = op4c8bab90080000 s := by
  evaluateScalar op4c8bab90080000
  all_goals try rfl

def op4d85ed (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.r13 s.undefBit.1 s.flags, rip := s.rip+3}

theorem op4d85ed_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩ s = op4d85ed s := by
  evaluateScalar op4d85ed
  all_goals try rfl

def op743e (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+62) else {s with rip := s.rip+2}

theorem op743e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 62, 2⟩ s = op743e s := by
  evaluateScalar op743e
  all_goals try rfl

def op488b8398080000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+2200)}, rip := s.rip+7}

theorem op488b8398080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2200}), 7⟩ s = op488b8398080000 s := by
  evaluateScalar op488b8398080000
  all_goals try rfl

def op48c1e007 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rax := s.regs.rax <<< 7}, flags := Flags.shiftFlags .shl .q s.regs.rax (s.regs.rax <<< 7) 7 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op48c1e007_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩ s = op48c1e007 s := by
  evaluateScalar op48c1e007
  all_goals try rfl

def op4c01e8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.r13}, flags := Flags.add .q s.regs.rax s.regs.r13 s.flags, rip := s.rip+3}

theorem op4c01e8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.reg .r13), 3⟩ s = op4c01e8 s := by
  evaluateScalar op4c01e8
  all_goals try rfl

def op498b3c07 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.r15+s.regs.rax+0)}, rip := s.rip+4}

theorem op498b3c07_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .r15, index := some .rax}), 4⟩ s = op498b3c07 s := by
  evaluateScalar op498b3c07
  all_goals try rfl

def op4885ff (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rdi s.undefBit.1 s.flags, rip := s.rip+3}

theorem op4885ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩ s = op4885ff s := by
  evaluateScalar op4885ff
  all_goals try rfl

def op7412 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+18) else {s with rip := s.rip+2}

theorem op7412_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 18, 2⟩ s = op7412 s := by
  evaluateScalar op7412
  all_goals try rfl

def ope8ab65ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-39509)}

theorem ope8ab65ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-39509)) = true) :
    step ⟨.call (.rel (-39509)), 5⟩ s = ope8ab65ffff s := by
  evaluateScalar ope8ab65ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4c89ef (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r13}, rip := s.rip+3}

theorem op4c89ef_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ s = op4c89ef s := by
  evaluateScalar op4c89ef
  all_goals try rfl

def ope89665ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-39530)}

theorem ope89665ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-39530)) = true) :
    step ⟨.call (.rel (-39530)), 5⟩ s = ope89665ffff s := by
  evaluateScalar ope89665ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488bbb48010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rbx+328)}, rip := s.rip+7}

theorem op488bbb48010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx, disp := 328}), 7⟩ s = op488bbb48010000 s := by
  evaluateScalar op488bbb48010000
  all_goals try rfl

def ope87d65ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-39555)}

theorem ope87d65ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-39555)) = true) :
    step ⟨.call (.rel (-39555)), 5⟩ s = ope87d65ffff s := by
  evaluateScalar ope87d65ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488dab58010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbx + 344}, rip := s.rip+7}

theorem op488dab58010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rbp {base := some .rbx, disp := 344}, 7⟩ s = op488dab58010000 s := by
  evaluateScalar op488dab58010000
  all_goals try rfl

def op41bc03000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := 3}, rip := s.rip+6}

theorem op41bc03000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .r12) (.imm 3), 6⟩ s = op41bc03000000 s := by
  evaluateScalar op41bc03000000
  all_goals try rfl

def op488bbd70010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rbp+368)}, rip := s.rip+7}

theorem op488bbd70010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 368}), 7⟩ s = op488bbd70010000 s := by
  evaluateScalar op488bbd70010000
  all_goals try rfl

def ope85765ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-39593)}

theorem ope85765ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-39593)) = true) :
    step ⟨.call (.rel (-39593)), 5⟩ s = ope85765ffff s := by
  evaluateScalar ope85765ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488bbd88010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rbp+392)}, rip := s.rip+7}

theorem op488bbd88010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 392}), 7⟩ s = op488bbd88010000 s := by
  evaluateScalar op488bbd88010000
  all_goals try rfl

def ope83e65ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-39618)}

theorem ope83e65ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-39618)) = true) :
    step ⟨.call (.rel (-39618)), 5⟩ s = ope83e65ffff s := by
  evaluateScalar ope83e65ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48c7857001000000000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+368) 0, rip := s.rip+11}

theorem op48c7857001000000000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbp, disp := 368}) (.imm 0), 11⟩ s = op48c7857001000000000000 s := by
  evaluateScalar op48c7857001000000000000
  all_goals try rfl

def op48c7858801000000000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+392) 0, rip := s.rip+11}

theorem op48c7858801000000000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbp, disp := 392}) (.imm 0), 11⟩ s = op48c7858801000000000000 s := by
  evaluateScalar op48c7858801000000000000
  all_goals try rfl

def op4881c5f0010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+496}, flags := Flags.add .q s.regs.rbp 496 s.flags, rip := s.rip+7}

theorem op4881c5f0010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.imm 496), 7⟩ s = op4881c5f0010000 s := by
  evaluateScalar op4881c5f0010000
  all_goals try rfl

def op49ffcc (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12-1},flags := Flags.dec .q s.regs.r12 s.flags,rip := s.rip+3}

theorem op49ffcc_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.un .dec .q (.reg .r12), 3⟩ s = op49ffcc s := by
  evaluateScalar op49ffcc
  all_goals try rfl

def op75ac (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+(-84)) else {s with rip := s.rip+2}

theorem op75ac_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne (-84), 2⟩ s = op75ac s := by
  evaluateScalar op75ac
  all_goals try rfl

def op4c8ba388080000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rbx+2184)}, rip := s.rip+7}

theorem op4c8ba388080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.mem {base := some .rbx, disp := 2184}), 7⟩ s = op4c8ba388080000 s := by
  evaluateScalar op4c8ba388080000
  all_goals try rfl

def op4983fcff (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 (-1) s.flags, rip := s.rip+4}

theorem op4983fcff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩ s = op4983fcff s := by
  evaluateScalar op4983fcff
  all_goals try rfl

def op7437 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+55) else {s with rip := s.rip+2}

theorem op7437_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 55, 2⟩ s = op7437 s := by
  evaluateScalar op7437
  all_goals try rfl

def op4c89642420 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.r12, rip := s.rip+5}

theorem op4c89642420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r12), 5⟩ s = op4c89642420 s := by
  evaluateScalar op4c89642420
  all_goals try rfl

def op498dbfa0030000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15 + 928}, rip := s.rip+7}

theorem op498dbfa0030000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩ s = op498dbfa0030000 s := by
  evaluateScalar op498dbfa0030000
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

def ope8946affff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-38252)}

theorem ope8946affff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-38252)) = true) :
    step ⟨.call (.rel (-38252)), 5⟩ s = ope8946affff s := by
  evaluateScalar ope8946affff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b442428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5}

theorem op488b442428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ s = op488b442428 s := by
  evaluateScalar op488b442428
  all_goals try rfl

def op498d0407 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r15 + s.regs.rax}, rip := s.rip+4}

theorem op498d0407_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩ s = op498d0407 s := by
  evaluateScalar op498d0407
  all_goals try rfl

def op4c8b6018 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rax+24)}, rip := s.rip+4}

theorem op4c8b6018_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.mem {base := some .rax, disp := 24}), 4⟩ s = op4c8b6018 s := by
  evaluateScalar op4c8b6018
  all_goals try rfl

def op488d742428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 40}, rip := s.rip+5}

theorem op488d742428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ s = op488d742428 s := by
  evaluateScalar op488d742428
  all_goals try rfl

def ope8fa1b0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(7162)}

theorem ope8fa1b0000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(7162)) = true) :
    step ⟨.call (.rel 7162), 5⟩ s = ope8fa1b0000 s := by
  evaluateScalar ope8fa1b0000
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opebc3 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(-61)}

theorem opebc3_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(-61)) = true) :
    step ⟨.jmp (.rel (-61)), 2⟩ s = opebc3 s := by
  evaluateScalar opebc3
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op31c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = op31c0 s := by
  evaluateScalar op31c0
  all_goals try rfl

def op488983f0070000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+2032) s.regs.rax, rip := s.rip+7}

theorem op488983f0070000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbx, disp := 2032}) (.reg .rax), 7⟩ s = op488983f0070000 s := by
  evaluateScalar op488983f0070000
  all_goals try rfl

def op48898390080000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+2192) s.regs.rax, rip := s.rip+7}

theorem op48898390080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbx, disp := 2192}) (.reg .rax), 7⟩ s = op48898390080000 s := by
  evaluateScalar op48898390080000
  all_goals try rfl

def op48898348010000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+328) s.regs.rax, rip := s.rip+7}

theorem op48898348010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbx, disp := 328}) (.reg .rax), 7⟩ s = op48898348010000 s := by
  evaluateScalar op48898348010000
  all_goals try rfl

def op894304 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rbx+4) (Value.trunc .d s.regs.rax), rip := s.rip+3}

theorem op894304_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.mem {base := some .rbx, disp := 4}) (.reg .rax), 3⟩ s = op894304 s := by
  evaluateScalar op894304
  all_goals try rfl

def op4883c448 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+72}, flags := Flags.add .q s.regs.rsp 72 s.flags, rip := s.rip+4}

theorem op4883c448_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ s = op4883c448 s := by
  evaluateScalar op4883c448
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

end Quic.ConnFree.X86_64
