import Proofs.QuicRecordSentX86Decode

namespace Quic.RecordSent.X86_64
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

def op4889f5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rsi}, rip := s.rip+3}

theorem op4889f5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ s = op4889f5 s := by
  evaluateScalar op4889f5
  all_goals try rfl

def op4c8b6500 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rbp+0)}, rip := s.rip+4}

theorem op4c8b6500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.mem {base := some .rbp}), 4⟩ s = op4c8b6500 s := by
  evaluateScalar op4c8b6500
  all_goals try rfl

def op4901dc (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+s.regs.rbx}, flags := Flags.add .q s.regs.r12 s.regs.rbx s.flags, rip := s.rip+3}

theorem op4901dc_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r12) (.reg .rbx), 3⟩ s = op4901dc s := by
  evaluateScalar op4901dc
  all_goals try rfl

def op4c89e7 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12}, rip := s.rip+3}

theorem op4c89e7_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩ s = op4c89e7 s := by
  evaluateScalar op4c89e7
  all_goals try rfl

def op498db424a8080000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12 + 2216}, rip := s.rip+8}

theorem op498db424a8080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .r12, disp := 2216}, 8⟩ s = op498db424a8080000 s := by
  evaluateScalar op498db424a8080000
  all_goals try rfl

def op488d542408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 8}, rip := s.rip+5}

theorem op488d542408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩ s = op488d542408 s := by
  evaluateScalar op488d542408
  all_goals try rfl

def ope8a4ffffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-92)}

theorem ope8a4ffffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-92)) = true) :
    step ⟨.call (.rel (-92)), 5⟩ s = ope8a4ffffff s := by
  evaluateScalar ope8a4ffffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b442408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5}

theorem op488b442408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op488b442408 s := by
  evaluateScalar op488b442408
  all_goals try rfl

def op4801d8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.rbx}, flags := Flags.add .q s.regs.rax s.regs.rbx s.flags, rip := s.rip+3}

theorem op4801d8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩ s = op4801d8 s := by
  evaluateScalar op4801d8
  all_goals try rfl

def op498b8c24a8080000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r12+2216)}, rip := s.rip+8}

theorem op498b8c24a8080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 2216}), 8⟩ s = op498b8c24a8080000 s := by
  evaluateScalar op498b8c24a8080000
  all_goals try rfl

def op4883c101 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+1}, flags := Flags.add .q s.regs.rcx 1 s.flags, rip := s.rip+4}

theorem op4883c101_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ s = op4883c101 s := by
  evaluateScalar op4883c101
  all_goals try rfl

def op49898c24a8080000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+2216) s.regs.rcx, rip := s.rip+8}

theorem op49898c24a8080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r12, disp := 2216}) (.reg .rcx), 8⟩ s = op49898c24a8080000 s := by
  evaluateScalar op49898c24a8080000
  all_goals try rfl

def op488b4d08 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbp+8)}, rip := s.rip+4}

theorem op488b4d08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ s = op488b4d08 s := by
  evaluateScalar op488b4d08
  all_goals try rfl

def op488908 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+0) s.regs.rcx, rip := s.rip+3}

theorem op488908_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rax}) (.reg .rcx), 3⟩ s = op488908 s := by
  evaluateScalar op488908
  all_goals try rfl

def op488b8bd0000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbx+208)}, rip := s.rip+7}

theorem op488b8bd0000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 208}), 7⟩ s = op488b8bd0000000 s := by
  evaluateScalar op488b8bd0000000
  all_goals try rfl

def op48894808 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+8) s.regs.rcx, rip := s.rip+4}

theorem op48894808_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rcx), 4⟩ s = op48894808 s := by
  evaluateScalar op48894808
  all_goals try rfl

def op4c8b6d18 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rbp+24)}, rip := s.rip+4}

theorem op4c8b6d18_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.mem {base := some .rbp, disp := 24}), 4⟩ s = op4c8b6d18 s := by
  evaluateScalar op4c8b6d18
  all_goals try rfl

def op488b5520 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rbp+32)}, rip := s.rip+4}

theorem op488b5520_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 32}), 4⟩ s = op488b5520 s := by
  evaluateScalar op488b5520
  all_goals try rfl

def op4889d1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3}

theorem op4889d1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op4889d1 s := by
  evaluateScalar op4889d1
  all_goals try rfl

def op48c1e108 (s : Cpu) : Cpu :=
  {s with oracle := s.undefBit.2.undefBit.2.undefBit.2.oracle, regs := {s.regs with rcx := s.regs.rcx * BitVec.twoPow 64 8}, flags := Flags.shiftFlags .shl .q s.regs.rcx (s.regs.rcx * BitVec.twoPow 64 8) 8 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op48c1e108_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rcx) (.imm8 8), 4⟩ s = op48c1e108 s := by
  evaluateScalar op48c1e108
  all_goals simp only [BitVec.shiftLeft_eq_mul_twoPow]
  all_goals try rfl

def op4c01e9 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+s.regs.r13}, flags := Flags.add .q s.regs.rcx s.regs.r13 s.flags, rip := s.rip+3}

theorem op4c01e9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.reg .r13), 3⟩ s = op4c01e9 s := by
  evaluateScalar op4c01e9
  all_goals try rfl

def op48034d10 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+(s.mem.readSize .q (s.regs.rbp+16))}, flags := Flags.add .q s.regs.rcx (s.mem.readSize .q (s.regs.rbp+16)) s.flags, rip := s.rip+4}

theorem op48034d10_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ s = op48034d10 s := by
  evaluateScalar op48034d10
  all_goals try rfl

def op48c1e110 (s : Cpu) : Cpu :=
  {s with oracle := s.undefBit.2.undefBit.2.undefBit.2.oracle, regs := {s.regs with rcx := s.regs.rcx * BitVec.twoPow 64 16}, flags := Flags.shiftFlags .shl .q s.regs.rcx (s.regs.rcx * BitVec.twoPow 64 16) 16 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op48c1e110_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rcx) (.imm8 16), 4⟩ s = op48c1e110 s := by
  evaluateScalar op48c1e110
  all_goals simp only [BitVec.shiftLeft_eq_mul_twoPow]
  all_goals try rfl

def op48034d28 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+(s.mem.readSize .q (s.regs.rbp+40))}, flags := Flags.add .q s.regs.rcx (s.mem.readSize .q (s.regs.rbp+40)) s.flags, rip := s.rip+4}

theorem op48034d28_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 40}), 4⟩ s = op48034d28 s := by
  evaluateScalar op48034d28
  all_goals try rfl

def op48894810 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+16) s.regs.rcx, rip := s.rip+4}

theorem op48894810_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.reg .rcx), 4⟩ s = op48894810 s := by
  evaluateScalar op48894810
  all_goals try rfl

def op488d7818 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax + 24}, rip := s.rip+4}

theorem op488d7818_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rax, disp := 24}, 4⟩ s = op488d7818 s := by
  evaluateScalar op488d7818
  all_goals try rfl

def op488d7530 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp + 48}, rip := s.rip+4}

theorem op488d7530_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rbp, disp := 48}, 4⟩ s = op488d7530 s := by
  evaluateScalar op488d7530
  all_goals try rfl

def op48c1e204 (s : Cpu) : Cpu :=
  {s with oracle := s.undefBit.2.undefBit.2.undefBit.2.oracle, regs := {s.regs with rdx := s.regs.rdx * BitVec.twoPow 64 4}, flags := Flags.shiftFlags .shl .q s.regs.rdx (s.regs.rdx * BitVec.twoPow 64 4) 4 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op48c1e204_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rdx) (.imm8 4), 4⟩ s = op48c1e204 s := by
  evaluateScalar op48c1e204
  all_goals simp only [BitVec.shiftLeft_eq_mul_twoPow]
  all_goals try rfl

def op4889542410 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rdx, rip := s.rip+5}

theorem op4889542410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩ s = op4889542410 s := by
  evaluateScalar op4889542410
  all_goals try rfl

def op488d542410 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 16}, rip := s.rip+5}

theorem op488d542410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩ s = op488d542410 s := by
  evaluateScalar op488d542410
  all_goals try rfl

def ope8f15affff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-42255)}

theorem ope8f15affff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-42255)) = true) :
    step ⟨.call (.rel (-42255)), 5⟩ s = ope8f15affff s := by
  evaluateScalar ope8f15affff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op49f7c504000000 (s : Cpu) : Cpu :=
  {s with oracle := s.undefBit.2.oracle, flags := Flags.logic .q (s.regs.r13 &&& 4) s.undefBit.1 s.flags,rip := s.rip+7}

theorem op49f7c504000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .r13) (.imm 4), 7⟩ s = op49f7c504000000 s := by
  evaluateScalar op49f7c504000000
  all_goals try rfl

def op7414 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+20) else {s with rip := s.rip+2}

theorem op7414_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 20, 2⟩ s = op7414 s := by
  evaluateScalar op7414
  all_goals try rfl

def op498b8c24b0080000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r12+2224)}, rip := s.rip+8}

theorem op498b8c24b0080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 2224}), 8⟩ s = op498b8c24b0080000 s := by
  evaluateScalar op498b8c24b0080000
  all_goals try rfl

def op49898c24b0080000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+2224) s.regs.rcx, rip := s.rip+8}

theorem op49898c24b0080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r12, disp := 2224}) (.reg .rcx), 8⟩ s = op49898c24b0080000 s := by
  evaluateScalar op49898c24b0080000
  all_goals try rfl

def op49f7c502000000 (s : Cpu) : Cpu :=
  {s with oracle := s.undefBit.2.oracle, flags := Flags.logic .q (s.regs.r13 &&& 2) s.undefBit.1 s.flags,rip := s.rip+7}

theorem op49f7c502000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .r13) (.imm 2), 7⟩ s = op49f7c502000000 s := by
  evaluateScalar op49f7c502000000
  all_goals try rfl

def op7442 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+66) else {s with rip := s.rip+2}

theorem op7442_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 66, 2⟩ s = op7442 s := by
  evaluateScalar op7442
  all_goals try rfl

def op488d7d10 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp + 16}, rip := s.rip+4}

theorem op488d7d10_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rbp, disp := 16}, 4⟩ s = op488d7d10 s := by
  evaluateScalar op488d7d10
  all_goals try rfl

def op488d742408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 8}, rip := s.rip+5}

theorem op488d742408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩ s = op488d742408 s := by
  evaluateScalar op488d742408
  all_goals try rfl

def ope87df7ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2179)}

theorem ope87df7ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-2179)) = true) :
    step ⟨.call (.rel (-2179)), 5⟩ s = ope87df7ffff s := by
  evaluateScalar ope87df7ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4c01e0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.r12}, flags := Flags.add .q s.regs.rax s.regs.r12 s.flags, rip := s.rip+3}

theorem op4c01e0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩ s = op4c01e0 s := by
  evaluateScalar op4c01e0
  all_goals try rfl

def op488b88e8010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rax+488)}, rip := s.rip+7}

theorem op488b88e8010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 488}), 7⟩ s = op488b88e8010000 s := by
  evaluateScalar op488b88e8010000
  all_goals try rfl

def op488988e8010000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+488) s.regs.rcx, rip := s.rip+7}

theorem op488988e8010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rax, disp := 488}) (.reg .rcx), 7⟩ s = op488988e8010000 s := by
  evaluateScalar op488988e8010000
  all_goals try rfl

def op48894840 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+64) s.regs.rcx, rip := s.rip+4}

theorem op48894840_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rax, disp := 64}) (.reg .rcx), 4⟩ s = op48894840 s := by
  evaluateScalar op48894840
  all_goals try rfl

def op488db3d0000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx + 208}, rip := s.rip+7}

theorem op488db3d0000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rbx, disp := 208}, 7⟩ s = op488db3d0000000 s := by
  evaluateScalar op488db3d0000000
  all_goals try rfl

def ope8190d0000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(3353)}

theorem ope8190d0000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(3353)) = true) :
    step ⟨.call (.rel 3353), 5⟩ s = ope8190d0000 s := by
  evaluateScalar ope8190d0000
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op31c0 (s : Cpu) : Cpu :=
  {s with oracle := s.undefBit.2.oracle, regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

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

end Quic.RecordSent.X86_64
