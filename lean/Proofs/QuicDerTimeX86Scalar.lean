import Proofs.QuicDerTimeX86Decode

namespace Quic.DerTime.X86_64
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

def op4889542440 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rdx, rip := s.rip+5}

theorem op4889542440_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdx), 5⟩ s = op4889542440 s := by
  evaluateScalar op4889542440
  all_goals try rfl

def op4c8b2e (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rsi+0)}, rip := s.rip+3}

theorem op4c8b2e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.mem {base := some .rsi}), 3⟩ s = op4c8b2e s := by
  evaluateScalar op4c8b2e
  all_goals try rfl

def op488b4608 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsi+8)}, rip := s.rip+4}

theorem op488b4608_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩ s = op488b4608 s := by
  evaluateScalar op488b4608
  all_goals try rfl

def op488b5610 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsi+16)}, rip := s.rip+4}

theorem op488b5610_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 16}), 4⟩ s = op488b5610 s := by
  evaluateScalar op488b5610
  all_goals try rfl

def op488d1c07 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rdi + s.regs.rax}, rip := s.rip+4}

theorem op488d1c07_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rbx {base := some .rdi, index := some .rax}, 4⟩ s = op488d1c07 s := by
  evaluateScalar op488d1c07
  all_goals try rfl

def op4829c2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rdx-s.regs.rax}, flags := Flags.sub .q s.regs.rdx s.regs.rax s.flags, rip := s.rip+3}

theorem op4829c2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rdx) (.reg .rax), 3⟩ s = op4829c2 s := by
  evaluateScalar op4829c2
  all_goals try rfl

def op4983fd17 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r13 23 s.flags, rip := s.rip+4}

theorem op4983fd17_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r13) (.imm 23), 4⟩ s = op4983fd17 s := by
  evaluateScalar op4983fd17
  all_goals try rfl

def op741b (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+27) else {s with rip := s.rip+2}

theorem op741b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 27, 2⟩ s = op741b s := by
  evaluateScalar op741b
  all_goals try rfl

def op4983fd18 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r13 24 s.flags, rip := s.rip+4}

theorem op4983fd18_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r13) (.imm 24), 4⟩ s = op4983fd18 s := by
  evaluateScalar op4983fd18
  all_goals try rfl

def op0f85d6010000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+470) else {s with rip := s.rip+6}

theorem op0f85d6010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 470, 6⟩ s = op0f85d6010000 s := by
  evaluateScalar op0f85d6010000
  all_goals try rfl

def op4883fa0f (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 15 s.flags, rip := s.rip+4}

theorem op4883fa0f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.imm 15), 4⟩ s = op4883fa0f s := by
  evaluateScalar op4883fa0f
  all_goals try rfl

def op0f85cc010000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+460) else {s with rip := s.rip+6}

theorem op0f85cc010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 460, 6⟩ s = op0f85cc010000 s := by
  evaluateScalar op0f85cc010000
  all_goals try rfl

def opbd04000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := 4}, rip := s.rip+5}

theorem opbd04000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rbp) (.imm 4), 5⟩ s = opbd04000000 s := by
  evaluateScalar opbd04000000
  all_goals try rfl

def opeb0f (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(15)}

theorem opeb0f_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(15)) = true) :
    step ⟨.jmp (.rel 15), 2⟩ s = opeb0f s := by
  evaluateScalar opeb0f
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4883fa0d (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 13 s.flags, rip := s.rip+4}

theorem op4883fa0d_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.imm 13), 4⟩ s = op4883fa0d s := by
  evaluateScalar op4883fa0d
  all_goals try rfl

def op0f85bb010000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+443) else {s with rip := s.rip+6}

theorem op0f85bb010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 443, 6⟩ s = op0f85bb010000 s := by
  evaluateScalar op0f85bb010000
  all_goals try rfl

def opbd02000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := 2}, rip := s.rip+5}

theorem opbd02000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rbp) (.imm 2), 5⟩ s = opbd02000000 s := by
  evaluateScalar opbd02000000
  all_goals try rfl

def op807c13ff5a (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .b (s.mem.readSize .b (s.regs.rbx+s.regs.rdx+(-1))) 90 s.flags, rip := s.rip+5}

theorem op807c13ff5a_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .rdx, disp := (-1)}) (.imm 90), 5⟩ s = op807c13ff5a s := by
  evaluateScalar op807c13ff5a
  all_goals try rfl

def op0f85ab010000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+427) else {s with rip := s.rip+6}

theorem op0f85ab010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 427, 6⟩ s = op0f85ab010000 s := by
  evaluateScalar op0f85ab010000
  all_goals try rfl

def op4c8d642410 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rsp + 16}, rip := s.rip+5}

theorem op4c8d642410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .r12 {base := some .rsp, disp := 16}, 5⟩ s = op4c8d642410 s := by
  evaluateScalar op4c8d642410
  all_goals try rfl

def op668b03 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .w s.regs.rax (s.mem.readSize .w (s.regs.rbx+0))}, rip := s.rip+3}

theorem op668b03_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .w (.reg .rax) (.mem {base := some .rbx}), 3⟩ s = op668b03 s := by
  evaluateScalar op668b03
  all_goals try rfl

def op6689442408 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .w (s.regs.rsp+8) (Value.trunc .w s.regs.rax), rip := s.rip+5}

theorem op6689442408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .w (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩ s = op6689442408 s := by
  evaluateScalar op6689442408
  all_goals try rfl

def op4883fd04 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 4 s.flags, rip := s.rip+4}

theorem op4883fd04_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rbp) (.imm 4), 4⟩ s = op4883fd04 s := by
  evaluateScalar op4883fd04
  all_goals try rfl

def op7509 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+9) else {s with rip := s.rip+2}

theorem op7509_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 9, 2⟩ s = op7509 s := by
  evaluateScalar op7509
  all_goals try rfl

def op668b4302 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .w s.regs.rax (s.mem.readSize .w (s.regs.rbx+2))}, rip := s.rip+4}

theorem op668b4302_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .w (.reg .rax) (.mem {base := some .rbx, disp := 2}), 4⟩ s = op668b4302 s := by
  evaluateScalar op668b4302
  all_goals try rfl

def op668944240a (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .w (s.regs.rsp+10) (Value.trunc .w s.regs.rax), rip := s.rip+5}

theorem op668944240a_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .w (.mem {base := some .rsp, disp := 10}) (.reg .rax), 5⟩ s = op668944240a s := by
  evaluateScalar op668944240a
  all_goals try rfl

def op48892c24 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+0) s.regs.rbp, rip := s.rip+4}

theorem op48892c24_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rbp), 4⟩ s = op48892c24 s := by
  evaluateScalar op48892c24
  all_goals try rfl

def op488d7c2408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp + 8}, rip := s.rip+5}

theorem op488d7c2408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rsp, disp := 8}, 5⟩ s = op488d7c2408 s := by
  evaluateScalar op488d7c2408
  all_goals try rfl

def op4889e6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp}, rip := s.rip+3}

theorem op4889e6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ s = op4889e6 s := by
  evaluateScalar op4889e6
  all_goals try rfl

def op4c89e2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r12}, rip := s.rip+3}

theorem op4c89e2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩ s = op4c89e2 s := by
  evaluateScalar op4c89e2
  all_goals try rfl

def ope830ffffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-208)}

theorem ope830ffffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-208)) = true) :
    step ⟨.call (.rel (-208)), 5⟩ s = ope830ffffff s := by
  evaluateScalar ope830ffffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4801eb (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rbx+s.regs.rbp}, flags := Flags.add .q s.regs.rbx s.regs.rbp s.flags, rip := s.rip+3}

theorem op4801eb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbx) (.reg .rbp), 3⟩ s = op4801eb s := by
  evaluateScalar op4801eb
  all_goals try rfl

def op4983c408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+8}, flags := Flags.add .q s.regs.r12 8 s.flags, rip := s.rip+4}

theorem op4983c408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r12) (.imm 8), 4⟩ s = op4983c408 s := by
  evaluateScalar op4983c408
  all_goals try rfl

def op488d442440 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rsp + 64}, rip := s.rip+5}

theorem op488d442440_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rax {base := some .rsp, disp := 64}, 5⟩ s = op488d442440 s := by
  evaluateScalar op488d442440
  all_goals try rfl

def op4939c4 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 s.regs.rax s.flags, rip := s.rip+3}

theorem op4939c4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r12) (.reg .rax), 3⟩ s = op4939c4 s := by
  evaluateScalar op4939c4
  all_goals try rfl

def op75bf (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+(-65)) else {s with rip := s.rip+2}

theorem op75bf_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne (-65), 2⟩ s = op75bf s := by
  evaluateScalar op75bf
  all_goals try rfl

def op488b6c2410 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.mem.readSize .q (s.regs.rsp+16)}, rip := s.rip+5}

theorem op488b6c2410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.mem {base := some .rsp, disp := 16}), 5⟩ s = op488b6c2410 s := by
  evaluateScalar op488b6c2410
  all_goals try rfl

def op4883fdff (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp (-1) s.flags, rip := s.rip+4}

theorem op4883fdff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rbp) (.imm (-1)), 4⟩ s = op4883fdff s := by
  evaluateScalar op4883fdff
  all_goals try rfl

def op0f8456010000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+342) else {s with rip := s.rip+6}

theorem op0f8456010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 342, 6⟩ s = op0f8456010000 s := by
  evaluateScalar op0f8456010000
  all_goals try rfl

def op7511 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+17) else {s with rip := s.rip+2}

theorem op7511_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 17, 2⟩ s = op7511 s := by
  evaluateScalar op7511
  all_goals try rfl

def op4883fd32 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 50 s.flags, rip := s.rip+4}

theorem op4883fd32_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rbp) (.imm 50), 4⟩ s = op4883fd32 s := by
  evaluateScalar op4883fd32
  all_goals try rfl

def op7304 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+4) else {s with rip := s.rip+2}

theorem op7304_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 4, 2⟩ s = op7304 s := by
  evaluateScalar op7304
  all_goals try rfl

def op4883c564 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+100}, flags := Flags.add .q s.regs.rbp 100 s.flags, rip := s.rip+4}

theorem op4883c564_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.imm 100), 4⟩ s = op4883c564 s := by
  evaluateScalar op4883c564
  all_goals try rfl

def op4881c56c070000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+1900}, flags := Flags.add .q s.regs.rbp 1900 s.flags, rip := s.rip+7}

theorem op4881c56c070000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbp) (.imm 1900), 7⟩ s = op4881c56c070000 s := by
  evaluateScalar op4881c56c070000
  all_goals try rfl

def op4885ed (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rbp s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885ed_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩ s = op4885ed s := by
  evaluateScalar op4885ed
  all_goals try rfl

def op0f8436010000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+310) else {s with rip := s.rip+6}

theorem op0f8436010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 310, 6⟩ s = op0f8436010000 s := by
  evaluateScalar op0f8436010000
  all_goals try rfl

def op4c8b642418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rsp+24)}, rip := s.rip+5}

theorem op4c8b642418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 24}), 5⟩ s = op4c8b642418 s := by
  evaluateScalar op4c8b642418
  all_goals try rfl

def op4c8b6c2420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rsp+32)}, rip := s.rip+5}

theorem op4c8b6c2420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 32}), 5⟩ s = op4c8b6c2420 s := by
  evaluateScalar op4c8b6c2420
  all_goals try rfl

def op498d4424ff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r12+(-1)}, rip := s.rip+5}

theorem op498d4424ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rax {base := some .r12, disp := (-1)}, 5⟩ s = op498d4424ff s := by
  evaluateScalar op498d4424ff
  all_goals try rfl

def op4883f80b (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 11 s.flags, rip := s.rip+4}

theorem op4883f80b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.imm 11), 4⟩ s = op4883f80b s := by
  evaluateScalar op4883f80b
  all_goals try rfl

def op0f871d010000 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+285) else {s with rip := s.rip+6}

theorem op0f871d010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 285, 6⟩ s = op0f871d010000 s := by
  evaluateScalar op0f871d010000
  all_goals try rfl

def op4d85ed (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.r13 s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4d85ed_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩ s = op4d85ed s := by
  evaluateScalar op4d85ed
  all_goals try rfl

def op0f8414010000 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+276) else {s with rip := s.rip+6}

theorem op0f8414010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 276, 6⟩ s = op0f8414010000 s := by
  evaluateScalar op0f8414010000
  all_goals try rfl

def op4983fc02 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 2 s.flags, rip := s.rip+4}

theorem op4983fc02_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r12) (.imm 2), 4⟩ s = op4983fc02 s := by
  evaluateScalar op4983fc02
  all_goals try rfl

def op7412 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+18) else {s with rip := s.rip+2}

theorem op7412_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 18, 2⟩ s = op7412 s := by
  evaluateScalar op7412
  all_goals try rfl

def op4c89e0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r12}, rip := s.rip+3}

theorem op4c89e0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩ s = op4c89e0 s := by
  evaluateScalar op4c89e0
  all_goals try rfl

def op48c1e803 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rax := s.regs.rax >>> 3}, flags := Flags.shiftFlags .shr .q s.regs.rax (s.regs.rax >>> 3) 3 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op48c1e803_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shr .q (.reg .rax) (.imm8 3), 4⟩ s = op48c1e803 s := by
  evaluateScalar op48c1e803
  all_goals try rfl

def op4c31e0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := s.regs.rax ^^^ s.regs.r12}, flags := Flags.logic .q (s.regs.rax ^^^ s.regs.r12) s.undefBit.1 s.flags, rip := s.rip+3}

theorem op4c31e0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .q (.reg .rax) (.reg .r12), 3⟩ s = op4c31e0 s := by
  evaluateScalar op4c31e0
  all_goals try rfl

def op83e001 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := Value.trunc .d (Value.trunc .d s.regs.rax &&& 1#64)},flags := Flags.logic .d (Value.trunc .d (Value.trunc .d s.regs.rax &&& 1#64)) s.undefBit.1 s.flags,rip := s.rip+3}

theorem op83e001_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩ s = op83e001 s := by
  evaluateScalar op83e001
  all_goals try rfl

def op83c01e (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .d (Value.trunc .d s.regs.rax+30)}, flags := Flags.add .d (Value.trunc .d s.regs.rax) 30 s.flags, rip := s.rip+3}

theorem op83c01e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .d (.reg .rax) (.imm 30), 3⟩ s = op83c01e s := by
  evaluateScalar op83c01e
  all_goals try rfl

def opeb22 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(34)}

theorem opeb22_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(34)) = true) :
    step ⟨.jmp (.rel 34), 2⟩ s = opeb22 s := by
  evaluateScalar opeb22
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4889e8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbp}, rip := s.rip+3}

theorem op4889e8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩ s = op4889e8 s := by
  evaluateScalar op4889e8
  all_goals try rfl

def op31d2 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rdx := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31d2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ s = op31d2 s := by
  evaluateScalar op31d2
  all_goals try rfl

def opb964000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 100}, rip := s.rip+5}

theorem opb964000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rcx) (.imm 100), 5⟩ s = opb964000000 s := by
  evaluateScalar opb964000000
  all_goals try rfl

def op48f7f1 (s : Cpu) : Cpu :=
  let pair := (Value.divPairU .q s.regs.rdx s.regs.rax s.regs.rcx).getD (0,0)
  {s.undefBit.2.undefBit.2.undefBit.2.undefBit.2.undefBit.2.undefBit.2 with
    regs := {s.regs with rax := pair.1, rdx := pair.2},
    flags := Flags.divFlags s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+3}

theorem op48f7f1_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : ∃ pair, Value.divPairU .q s.regs.rdx s.regs.rax s.regs.rcx = some pair) :
    step ⟨.muldiv .div .q (.reg .rcx), 3⟩ s = op48f7f1 s := by
  evaluateScalar op48f7f1
  all_goals try rfl
  all_goals obtain ⟨⟨a,b⟩,h⟩ := h1; rw [h]; rfl

def op4885d2 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rdx s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885d2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ s = op4885d2 s := by
  evaluateScalar op4885d2
  all_goals try rfl

def op480f45c5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := if Cc.ne.eval s.flags then s.regs.rbp else s.regs.rax}, rip := s.rip+4}

theorem op480f45c5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.cmov .ne .q .rax (.reg .rbp), 4⟩ s = op480f45c5 s := by
  evaluateScalar op480f45c5
  all_goals try rfl

def opa903000000 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax &&& 3) s.undefBit.1 s.flags,rip := s.rip+5}

theorem opa903000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .d (.reg .rax) (.imm 3), 5⟩ s = opa903000000 s := by
  evaluateScalar opa903000000
  all_goals try rfl

def op0f94c0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .b s.regs.rax (if Cc.e.eval s.flags then 1 else 0)}, rip := s.rip+3}

theorem op0f94c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.setcc .e (.reg .rax), 3⟩ s = op0f94c0 s := by
  evaluateScalar op0f94c0
  all_goals try rfl

def op0fb6c0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .b s.regs.rax}, rip := s.rip+3}

theorem op0fb6c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩ s = op0fb6c0 s := by
  evaluateScalar op0fb6c0
  all_goals try rfl

def op83c01c (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .d (Value.trunc .d s.regs.rax+28)}, flags := Flags.add .d (Value.trunc .d s.regs.rax) 28 s.flags, rip := s.rip+3}

theorem op83c01c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .d (.reg .rax) (.imm 28), 3⟩ s = op83c01c s := by
  evaluateScalar op83c01c
  all_goals try rfl

def op4939c5 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r13 s.regs.rax s.flags, rip := s.rip+3}

theorem op4939c5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r13) (.reg .rax), 3⟩ s = op4939c5 s := by
  evaluateScalar op4939c5
  all_goals try rfl

def op0f87d1000000 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+209) else {s with rip := s.rip+6}

theorem op0f87d1000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 209, 6⟩ s = op0f87d1000000 s := by
  evaluateScalar op0f87d1000000
  all_goals try rfl

def op488b442428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5}

theorem op488b442428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ s = op488b442428 s := by
  evaluateScalar op488b442428
  all_goals try rfl

def op488b542430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+48)}, rip := s.rip+5}

theorem op488b542430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩ s = op488b542430 s := by
  evaluateScalar op488b542430
  all_goals try rfl

def op488b4c2438 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+56)}, rip := s.rip+5}

theorem op488b4c2438_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩ s = op488b4c2438 s := by
  evaluateScalar op488b4c2438
  all_goals try rfl

def op4883f817 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 23 s.flags, rip := s.rip+4}

theorem op4883f817_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.imm 23), 4⟩ s = op4883f817 s := by
  evaluateScalar op4883f817
  all_goals try rfl

def op0f87b8000000 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+184) else {s with rip := s.rip+6}

theorem op0f87b8000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 184, 6⟩ s = op0f87b8000000 s := by
  evaluateScalar op0f87b8000000
  all_goals try rfl

def op4883fa3b (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 59 s.flags, rip := s.rip+4}

theorem op4883fa3b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.imm 59), 4⟩ s = op4883fa3b s := by
  evaluateScalar op4883fa3b
  all_goals try rfl

def op0f87ae000000 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+174) else {s with rip := s.rip+6}

theorem op0f87ae000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 174, 6⟩ s = op0f87ae000000 s := by
  evaluateScalar op0f87ae000000
  all_goals try rfl

def op4883f93b (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 59 s.flags, rip := s.rip+4}

theorem op4883f93b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.imm 59), 4⟩ s = op4883f93b s := by
  evaluateScalar op4883f93b
  all_goals try rfl

def op0f87a4000000 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+164) else {s with rip := s.rip+6}

theorem op0f87a4000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 164, 6⟩ s = op0f87a4000000 s := by
  evaluateScalar op0f87a4000000
  all_goals try rfl

def op4869c0100e0000 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rax := (Value.imulPair .q s.regs.rax 3600).1}, flags := Flags.mulFlags (Value.imulOverflow .q s.regs.rax 3600) s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+7}

theorem op4869c0100e0000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.imulr .q .rax (.reg .rax) (some 3600), 7⟩ s = op4869c0100e0000 s := by
  evaluateScalar op4869c0100e0000
  all_goals try rfl

def op486bd23c (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rdx := (Value.imulPair .q s.regs.rdx 60).1}, flags := Flags.mulFlags (Value.imulOverflow .q s.regs.rdx 60) s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+4}

theorem op486bd23c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.imulr .q .rdx (.reg .rdx) (some 60), 4⟩ s = op486bd23c s := by
  evaluateScalar op486bd23c
  all_goals try rfl

def op4801d0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.rdx}, flags := Flags.add .q s.regs.rax s.regs.rdx s.flags, rip := s.rip+3}

theorem op4801d0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩ s = op4801d0 s := by
  evaluateScalar op4801d0
  all_goals try rfl

def op4801c8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.rcx}, flags := Flags.add .q s.regs.rax s.regs.rcx s.flags, rip := s.rip+3}

theorem op4801c8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩ s = op4801c8 s := by
  evaluateScalar op4801c8
  all_goals try rfl

def op48890424 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+0) s.regs.rax, rip := s.rip+4}

theorem op48890424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ s = op48890424 s := by
  evaluateScalar op48890424
  all_goals try rfl

def op7703 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+2+3) else {s with rip := s.rip+2}

theorem op7703_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .a 3, 2⟩ s = op7703 s := by
  evaluateScalar op7703
  all_goals try rfl

def op48ffcd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp-1}, flags := Flags.dec .q s.regs.rbp s.flags,rip := s.rip+3}

theorem op48ffcd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.un .dec .q (.reg .rbp), 3⟩ s = op48ffcd s := by
  evaluateScalar op48ffcd
  all_goals try rfl

def opb990010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 400}, rip := s.rip+5}

theorem opb990010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rcx) (.imm 400), 5⟩ s = opb990010000 s := by
  evaluateScalar opb990010000
  all_goals try rfl

def op4989c0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rax}, rip := s.rip+3}

theorem op4989c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩ s = op4989c0 s := by
  evaluateScalar op4989c0
  all_goals try rfl

def op4989d1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.rdx}, rip := s.rip+3}

theorem op4989d1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩ s = op4989d1 s := by
  evaluateScalar op4989d1
  all_goals try rfl

def op498d442409 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r12 + 9}, rip := s.rip+5}

theorem op498d442409_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rax {base := some .r12, disp := 9}, 5⟩ s = op498d442409 s := by
  evaluateScalar op498d442409
  all_goals try rfl

def opb90c000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 12}, rip := s.rip+5}

theorem opb90c000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rcx) (.imm 12), 5⟩ s = opb90c000000 s := by
  evaluateScalar opb90c000000
  all_goals try rfl

def op4869c299000000 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rax := (Value.imulPair .q s.regs.rdx 153).1}, flags := Flags.mulFlags (Value.imulOverflow .q s.regs.rdx 153) s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+7}

theorem op4869c299000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.imulr .q .rax (.reg .rdx) (some 153), 7⟩ s = op4869c299000000 s := by
  evaluateScalar op4869c299000000
  all_goals try rfl

def op4883c002 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+2}, flags := Flags.add .q s.regs.rax 2 s.flags, rip := s.rip+4}

theorem op4883c002_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.imm 2), 4⟩ s = op4883c002 s := by
  evaluateScalar op4883c002
  all_goals try rfl

def opb905000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 5}, rip := s.rip+5}

theorem opb905000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rcx) (.imm 5), 5⟩ s = opb905000000 s := by
  evaluateScalar opb905000000
  all_goals try rfl

def op4c01e8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.r13}, flags := Flags.add .q s.regs.rax s.regs.r13 s.flags, rip := s.rip+3}

theorem op4c01e8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.reg .r13), 3⟩ s = op4c01e8 s := by
  evaluateScalar op4c01e8
  all_goals try rfl

def op48ffc8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-1}, flags := Flags.dec .q s.regs.rax s.flags,rip := s.rip+3}

theorem op48ffc8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.un .dec .q (.reg .rax), 3⟩ s = op48ffc8 s := by
  evaluateScalar op48ffc8
  all_goals try rfl

def op4989c2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.rax}, rip := s.rip+3}

theorem op4989c2_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r10) (.reg .rax), 3⟩ s = op4989c2 s := by
  evaluateScalar op4989c2
  all_goals try rfl

def op4d69d96d010000 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with r11 := (Value.imulPair .q s.regs.r9 365).1}, flags := Flags.mulFlags (Value.imulOverflow .q s.regs.r9 365) s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+7}

theorem op4d69d96d010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.imulr .q .r11 (.reg .r9) (some 365), 7⟩ s = op4d69d96d010000 s := by
  evaluateScalar op4d69d96d010000
  all_goals try rfl

def op4c89c8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r9}, rip := s.rip+3}

theorem op4c89c8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩ s = op4c89c8 s := by
  evaluateScalar op4c89c8
  all_goals try rfl

def op48c1e802 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rax := s.regs.rax >>> 2}, flags := Flags.shiftFlags .shr .q s.regs.rax (s.regs.rax >>> 2) 2 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op48c1e802_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shr .q (.reg .rax) (.imm8 2), 4⟩ s = op48c1e802 s := by
  evaluateScalar op48c1e802
  all_goals try rfl

def op4901c3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := s.regs.r11+s.regs.rax}, flags := Flags.add .q s.regs.r11 s.regs.rax s.flags, rip := s.rip+3}

theorem op4901c3_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r11) (.reg .rax), 3⟩ s = op4901c3 s := by
  evaluateScalar op4901c3
  all_goals try rfl

def op4929c3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := s.regs.r11-s.regs.rax}, flags := Flags.sub .q s.regs.r11 s.regs.rax s.flags, rip := s.rip+3}

theorem op4929c3_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .r11) (.reg .rax), 3⟩ s = op4929c3 s := by
  evaluateScalar op4929c3
  all_goals try rfl

def op4d01d3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := s.regs.r11+s.regs.r10}, flags := Flags.add .q s.regs.r11 s.regs.r10 s.flags, rip := s.rip+3}

theorem op4d01d3_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r11) (.reg .r10), 3⟩ s = op4d01d3 s := by
  evaluateScalar op4d01d3
  all_goals try rfl

def op4969c0b13a0200 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rax := (Value.imulPair .q s.regs.r8 146097).1}, flags := Flags.mulFlags (Value.imulOverflow .q s.regs.r8 146097) s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+7}

theorem op4969c0b13a0200_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.imulr .q .rax (.reg .r8) (some 146097), 7⟩ s = op4969c0b13a0200 s := by
  evaluateScalar op4969c0b13a0200
  all_goals try rfl

def op4c01d8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.r11}, flags := Flags.add .q s.regs.rax s.regs.r11 s.flags, rip := s.rip+3}

theorem op4c01d8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.reg .r11), 3⟩ s = op4c01d8 s := by
  evaluateScalar op4c01d8
  all_goals try rfl

def op482d6cfa0a00 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-719468}, flags := Flags.sub .q s.regs.rax 719468 s.flags, rip := s.rip+6}

theorem op482d6cfa0a00_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (.imm 719468), 6⟩ s = op482d6cfa0a00 s := by
  evaluateScalar op482d6cfa0a00
  all_goals try rfl

def op4869c080510100 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rax := (Value.imulPair .q s.regs.rax 86400).1}, flags := Flags.mulFlags (Value.imulOverflow .q s.regs.rax 86400) s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+7}

theorem op4869c080510100_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.imulr .q .rax (.reg .rax) (some 86400), 7⟩ s = op4869c080510100 s := by
  evaluateScalar op4869c080510100
  all_goals try rfl

def op48030424 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+(s.mem.readSize .q s.regs.rsp)}, flags := Flags.add .q s.regs.rax (s.mem.readSize .q s.regs.rsp) s.flags, rip := s.rip+4}

theorem op48030424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ s = op48030424 s := by
  evaluateScalar op48030424
  all_goals try rfl

def opb901000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 1}, rip := s.rip+5}

theorem opb901000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩ s = opb901000000 s := by
  evaluateScalar opb901000000
  all_goals try rfl

def opeb04 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(4)}

theorem opeb04_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(4)) = true) :
    step ⟨.jmp (.rel 4), 2⟩ s = opeb04 s := by
  evaluateScalar opeb04
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op31c9 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31c9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = op31c9 s := by
  evaluateScalar op31c9
  all_goals try rfl

def op31c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = op31c0 s := by
  evaluateScalar op31c0
  all_goals try rfl

def op488b542440 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+64)}, rip := s.rip+5}

theorem op488b542440_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ s = op488b542440 s := by
  evaluateScalar op488b542440
  all_goals try rfl

def op48890a (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdx+0) s.regs.rcx, rip := s.rip+3}

theorem op48890a_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩ s = op48890a s := by
  evaluateScalar op48890a
  all_goals try rfl

def op48894208 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdx+8) s.regs.rax, rip := s.rip+4}

theorem op48894208_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdx, disp := 8}) (.reg .rax), 4⟩ s = op48894208 s := by
  evaluateScalar op48894208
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

end Quic.DerTime.X86_64
