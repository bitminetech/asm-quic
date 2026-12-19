import Proofs.QuicCryptoOutX86Decode

namespace Quic.CryptoOut.X86_64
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

def op4889fb (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rdi}, rip := s.rip+3}

theorem op4889fb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ s = op4889fb s := by
  evaluateScalar op4889fb
  all_goals try rfl

def op4989f5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rsi}, rip := s.rip+3}

theorem op4989f5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩ s = op4989f5 s := by
  evaluateScalar op4989f5
  all_goals try rfl

def op4c8b22 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rdx+0)}, rip := s.rip+3}

theorem op4c8b22_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.mem {base := some .rdx}), 3⟩ s = op4c8b22 s := by
  evaluateScalar op4c8b22
  all_goals try rfl

def op4901dc (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+s.regs.rbx}, flags := Flags.add .q s.regs.r12 s.regs.rbx s.flags, rip := s.rip+3}

theorem op4901dc_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r12) (.reg .rbx), 3⟩ s = op4901dc s := by
  evaluateScalar op4901dc
  all_goals try rfl

def op488b6a08 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.mem.readSize .q (s.regs.rdx+8)}, rip := s.rip+4}

theorem op488b6a08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.mem {base := some .rdx, disp := 8}), 4⟩ s = op488b6a08 s := by
  evaluateScalar op488b6a08
  all_goals try rfl

def op4801dd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+s.regs.rbx}, flags := Flags.add .q s.regs.rbp s.regs.rbx s.flags, rip := s.rip+3}

theorem op4801dd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.reg .rbx), 3⟩ s = op4801dd s := by
  evaluateScalar op4801dd
  all_goals try rfl

def op488b5210 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rdx+16)}, rip := s.rip+4}

theorem op488b5210_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx, disp := 16}), 4⟩ s = op488b5210 s := by
  evaluateScalar op488b5210
  all_goals try rfl

def op48891424 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+0) s.regs.rdx, rip := s.rip+4}

theorem op48891424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩ s = op48891424 s := by
  evaluateScalar op48891424
  all_goals try rfl

def op4881faf00f0000 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 4080 s.flags, rip := s.rip+7}

theorem op4881faf00f0000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.imm 4080), 7⟩ s = op4881faf00f0000 s := by
  evaluateScalar op4881faf00f0000
  all_goals try rfl

def op0f87be000000 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+190) else {s with rip := s.rip+6}

theorem op0f87be000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 190, 6⟩ s = op0f87be000000 s := by
  evaluateScalar op0f87be000000
  all_goals try rfl

def op48c7c1101d0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 7440}, rip := s.rip+7}

theorem op48c7c1101d0000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.imm 7440), 7⟩ s = op48c7c1101d0000 s := by
  evaluateScalar op48c7c1101d0000
  all_goals try rfl

def op4829d1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rdx}, flags := Flags.sub .q s.regs.rcx s.regs.rdx s.flags, rip := s.rip+3}

theorem op4829d1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩ s = op4829d1 s := by
  evaluateScalar op4829d1
  all_goals try rfl

def op48394d00 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbp)) (Value.trunc .q s.regs.rcx) s.flags, rip := s.rip+4}

theorem op48394d00_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rbp}) (.reg .rcx), 4⟩ s = op48394d00 s := by
  evaluateScalar op48394d00
  all_goals try rfl

def op0f87aa000000 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+170) else {s with rip := s.rip+6}

theorem op0f87aa000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 170, 6⟩ s = op0f87aa000000 s := by
  evaluateScalar op0f87aa000000
  all_goals try rfl

def op49833c2400 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r12)) (Value.trunc .q 0) s.flags, rip := s.rip+5}

theorem op49833c2400_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .r12}) (.imm 0), 5⟩ s = op49833c2400 s := by
  evaluateScalar op49833c2400
  all_goals try rfl

def op753d (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+61) else {s with rip := s.rip+2}

theorem op753d_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 61, 2⟩ s = op753d s := by
  evaluateScalar op753d
  all_goals try rfl

def op48c7442410f00f0000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) 4080, rip := s.rip+9}

theorem op48c7442410f00f0000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 4080), 9⟩ s = op48c7442410f00f0000 s := by
  evaluateScalar op48c7442410f00f0000
  all_goals try rfl

def op4889df (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx}, rip := s.rip+3}

theorem op4889df_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ s = op4889df s := by
  evaluateScalar op4889df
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

def ope848acffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-21432)}

theorem ope848acffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-21432)) = true) :
    step ⟨.call (.rel (-21432)), 5⟩ s = ope848acffff s := by
  evaluateScalar ope848acffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b442418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+24)}, rip := s.rip+5}

theorem op488b442418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ s = op488b442418 s := by
  evaluateScalar op488b442418
  all_goals try rfl

def op4885c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = op4885c0 s := by
  evaluateScalar op4885c0
  all_goals try rfl

def op7477 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+119) else {s with rip := s.rip+2}

theorem op7477_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 119, 2⟩ s = op7477 s := by
  evaluateScalar op7477
  all_goals try rfl

def op49890424 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+0) s.regs.rax, rip := s.rip+4}

theorem op49890424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩ s = op49890424 s := by
  evaluateScalar op49890424
  all_goals try rfl

def op49c744240800000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+8) 0, rip := s.rip+9}

theorem op49c744240800000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm 0), 9⟩ s = op49c744240800000000 s := by
  evaluateScalar op49c744240800000000
  all_goals try rfl

def op49c744241000000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+16) 0, rip := s.rip+9}

theorem op49c744241000000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.imm 0), 9⟩ s = op49c744241000000000 s := by
  evaluateScalar op49c744241000000000
  all_goals try rfl

def opeb11 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(17)}

theorem opeb11_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(17)) = true) :
    step ⟨.jmp (.rel 17), 2⟩ s = opeb11 s := by
  evaluateScalar opeb11
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48c7c1f00f0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 4080}, rip := s.rip+7}

theorem op48c7c1f00f0000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.imm 4080), 7⟩ s = op48c7c1f00f0000 s := by
  evaluateScalar op48c7c1f00f0000
  all_goals try rfl

def op49394c2408 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r12+8)) (Value.trunc .q s.regs.rcx) s.flags, rip := s.rip+5}

theorem op49394c2408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .r12, disp := 8}) (.reg .rcx), 5⟩ s = op49394c2408 s := by
  evaluateScalar op49394c2408
  all_goals try rfl

def op7755 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+2+85) else {s with rip := s.rip+2}

theorem op7755_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 85, 2⟩ s = op7755 s := by
  evaluateScalar op7755
  all_goals try rfl

def op48c744240800000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) 0, rip := s.rip+9}

theorem op48c744240800000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩ s = op48c744240800000000 s := by
  evaluateScalar op48c744240800000000
  all_goals try rfl

def op4889ef (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp}, rip := s.rip+3}

theorem op4889ef_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ s = op4889ef s := by
  evaluateScalar op4889ef
  all_goals try rfl

def op4c89ee (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13}, rip := s.rip+3}

theorem op4c89ee_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ s = op4c89ee s := by
  evaluateScalar op4c89ee
  all_goals try rfl

def op488d1424 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp}, rip := s.rip+4}

theorem op488d1424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp}, 4⟩ s = op488d1424 s := by
  evaluateScalar op488d1424
  all_goals try rfl

def ope8edf7ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2067)}

theorem ope8edf7ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-2067)) = true) :
    step ⟨.call (.rel (-2067)), 5⟩ s = ope8edf7ffff s := by
  evaluateScalar ope8edf7ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op498b3c24 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.r12+0)}, rip := s.rip+4}

theorem op498b3c24_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .r12}), 4⟩ s = op498b3c24 s := by
  evaluateScalar op498b3c24
  all_goals try rfl

def op4801df (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+s.regs.rbx}, flags := Flags.add .q s.regs.rdi s.regs.rbx s.flags, rip := s.rip+3}

theorem op4801df_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩ s = op4801df s := by
  evaluateScalar op4801df
  all_goals try rfl

def op498b4c2408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r12+8)}, rip := s.rip+5}

theorem op498b4c2408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 8}), 5⟩ s = op498b4c2408 s := by
  evaluateScalar op498b4c2408
  all_goals try rfl

def op4801cf (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+s.regs.rcx}, flags := Flags.add .q s.regs.rdi s.regs.rcx s.flags, rip := s.rip+3}

theorem op4801cf_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rdi) (.reg .rcx), 3⟩ s = op4801cf s := by
  evaluateScalar op4801cf
  all_goals try rfl

def op488b1424 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+0)}, rip := s.rip+4}

theorem op488b1424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩ s = op488b1424 s := by
  evaluateScalar op488b1424
  all_goals try rfl

def op4801d1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+s.regs.rdx}, flags := Flags.add .q s.regs.rcx s.regs.rdx s.flags, rip := s.rip+3}

theorem op4801d1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.reg .rdx), 3⟩ s = op4801d1 s := by
  evaluateScalar op4801d1
  all_goals try rfl

def op31c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = op31c0 s := by
  evaluateScalar op31c0
  all_goals try rfl

def op4839d0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.rdx s.flags, rip := s.rip+3}

theorem op4839d0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩ s = op4839d0 s := by
  evaluateScalar op4839d0
  all_goals try rfl

def op7410 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+16) else {s with rip := s.rip+2}

theorem op7410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 16, 2⟩ s = op7410 s := by
  evaluateScalar op7410
  all_goals try rfl

def op4d0fb6440500 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := Value.trunc .b (s.mem.readSize .b (s.regs.r13+s.regs.rax))}, rip := s.rip+6}

theorem op4d0fb6440500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .q .b .r8 (.mem {base := some .r13, index := some .rax}), 6⟩ s = op4d0fb6440500 s := by
  evaluateScalar op4d0fb6440500
  all_goals try rfl

def op44880407 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rdi+s.regs.rax) (Value.trunc .b s.regs.r8), rip := s.rip+4}

theorem op44880407_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rdi, index := some .rax}) (.reg .r8), 4⟩ s = op44880407 s := by
  evaluateScalar op44880407
  all_goals try rfl

def op4883c001 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+1}, flags := Flags.add .q s.regs.rax 1 s.flags, rip := s.rip+4}

theorem op4883c001_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ s = op4883c001 s := by
  evaluateScalar op4883c001
  all_goals try rfl

def opebeb (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(-21)}

theorem opebeb_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(-21)) = true) :
    step ⟨.jmp (.rel (-21)), 2⟩ s = opebeb s := by
  evaluateScalar opebeb
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op49894c2408 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+8) s.regs.rcx, rip := s.rip+5}

theorem op49894c2408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rcx), 5⟩ s = op49894c2408 s := by
  evaluateScalar op49894c2408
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

def opb802000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 2}, rip := s.rip+5}

theorem opb802000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ s = opb802000000 s := by
  evaluateScalar opb802000000
  all_goals try rfl

def opeb05 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(5)}

theorem opeb05_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(5)) = true) :
    step ⟨.jmp (.rel 5), 2⟩ s = opeb05 s := by
  evaluateScalar opeb05
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opb801000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 1}, rip := s.rip+5}

theorem opb801000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ s = opb801000000 s := by
  evaluateScalar opb801000000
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

end Quic.CryptoOut.X86_64
