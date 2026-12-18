import Proofs.QuicPeerStreamX86Decode

namespace Quic.PeerStream.X86_64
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

def op4989d5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rdx}, rip := s.rip+3}

theorem op4989d5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩ s = op4989d5 s := by
  evaluateScalar op4989d5
  all_goals try rfl

def op488b1e (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.mem.readSize .q (s.regs.rsi+0)}, rip := s.rip+3}

theorem op488b1e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩ s = op488b1e s := by
  evaluateScalar op488b1e
  all_goals try rfl

def op48891c24 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+0) s.regs.rbx, rip := s.rip+4}

theorem op48891c24_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rbx), 4⟩ s = op48891c24 s := by
  evaluateScalar op48891c24
  all_goals try rfl

def op4801fb (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rbx+s.regs.rdi}, flags := Flags.add .q s.regs.rbx s.regs.rdi s.flags, rip := s.rip+3}

theorem op4801fb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbx) (.reg .rdi), 3⟩ s = op4801fb s := by
  evaluateScalar op4801fb
  all_goals try rfl

def op488b6e08 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.mem.readSize .q (s.regs.rsi+8)}, rip := s.rip+4}

theorem op488b6e08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩ s = op488b6e08 s := by
  evaluateScalar op488b6e08
  all_goals try rfl

def op31c9 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31c9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = op31c9 s := by
  evaluateScalar op31c9
  all_goals try rfl

def op40f6c502 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((Value.trunc .b s.regs.rbp) &&& 2#64) s.undefBit.1 s.flags,rip := s.rip+4}

theorem op40f6c502_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .b (.reg .rbp) (.imm 2), 4⟩ s = op40f6c502 s := by
  evaluateScalar op40f6c502
  all_goals try rfl

def op7546 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+70) else {s with rip := s.rip+2}

theorem op7546_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 70, 2⟩ s = op7546 s := by
  evaluateScalar op7546
  all_goals try rfl

def op488d5608 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsi + 8}, rip := s.rip+4}

theorem op488d5608_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsi, disp := 8}, 4⟩ s = op488d5608 s := by
  evaluateScalar op488d5608
  all_goals try rfl

def op488db388080000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx + 2184}, rip := s.rip+7}

theorem op488db388080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rbx, disp := 2184}, 7⟩ s = op488db388080000 s := by
  evaluateScalar op488db388080000
  all_goals try rfl

def op488d4c2408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp + 8}, rip := s.rip+5}

theorem op488d4c2408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rcx {base := some .rsp, disp := 8}, 5⟩ s = op488d4c2408 s := by
  evaluateScalar op488d4c2408
  all_goals try rfl

def ope8b1f7ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2127)}

theorem ope8b1f7ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-2127)) = true) :
    step ⟨.call (.rel (-2127)), 5⟩ s = ope8b1f7ffff s := by
  evaluateScalar ope8b1f7ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b4c2408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5}

theorem op488b4c2408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op488b4c2408 s := by
  evaluateScalar op488b4c2408
  all_goals try rfl

def op4883f9ff (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx (-1) s.flags, rip := s.rip+4}

theorem op4883f9ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩ s = op4883f9ff s := by
  evaluateScalar op4883f9ff
  all_goals try rfl

def op0f858b000000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+139) else {s with rip := s.rip+6}

theorem op0f858b000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 139, 6⟩ s = op0f858b000000 s := by
  evaluateScalar op0f858b000000
  all_goals try rfl

def op4989ec (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rbp}, rip := s.rip+3}

theorem op4989ec_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.reg .rbp), 3⟩ s = op4989ec s := by
  evaluateScalar op4989ec
  all_goals try rfl

def op49c1ec02 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with r12 := s.regs.r12 >>> 2}, flags := Flags.shiftFlags .shr .q s.regs.r12 (s.regs.r12 >>> 2) 2 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem op49c1ec02_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.shift .shr .q (.reg .r12) (.imm8 2), 4⟩ s = op49c1ec02 s := by
  evaluateScalar op49c1ec02
  all_goals try rfl

def op83e501 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rbp := Value.trunc .d (Value.trunc .d s.regs.rbp &&& 1#64)},flags := Flags.logic .d (Value.trunc .d (Value.trunc .d s.regs.rbp &&& 1#64)) s.undefBit.1 s.flags,rip := s.rip+3}

theorem op83e501_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .and .d (.reg .rbp) (.imm 1), 3⟩ s = op83e501 s := by
  evaluateScalar op83e501
  all_goals try rfl

def op483b6b10 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp (s.mem.readSize .q (s.regs.rbx+16)) s.flags, rip := s.rip+4}

theorem op483b6b10_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rbp) (.mem {base := some .rbx, disp := 16}), 4⟩ s = op483b6b10 s := by
  evaluateScalar op483b6b10
  all_goals try rfl

def op7517 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+23) else {s with rip := s.rip+2}

theorem op7517_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 23, 2⟩ s = op7517 s := by
  evaluateScalar op7517
  all_goals try rfl

def op4c3ba368080000 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 (s.mem.readSize .q (s.regs.rbx+2152)) s.flags, rip := s.rip+7}

theorem op4c3ba368080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 2152}), 7⟩ s = op4c3ba368080000 s := by
  evaluateScalar op4c3ba368080000
  all_goals try rfl

def op7270 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+112) else {s with rip := s.rip+2}

theorem op7270_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b 112, 2⟩ s = op7270 s := by
  evaluateScalar op7270
  all_goals try rfl

def opb805000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 5}, rip := s.rip+5}

theorem opb805000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 5), 5⟩ s = opb805000000 s := by
  evaluateScalar opb805000000
  all_goals try rfl

def opeb69 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(105)}

theorem opeb69_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(105)) = true) :
    step ⟨.jmp (.rel 105), 2⟩ s = opeb69 s := by
  evaluateScalar opeb69
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opb804000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 4}, rip := s.rip+5}

theorem opb804000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 4), 5⟩ s = opb804000000 s := by
  evaluateScalar opb804000000
  all_goals try rfl

def opeb62 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(98)}

theorem opeb62_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(98)) = true) :
    step ⟨.jmp (.rel 98), 2⟩ s = opeb62 s := by
  evaluateScalar opeb62
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4c3ba378080000 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 (s.mem.readSize .q (s.regs.rbx+2168)) s.flags, rip := s.rip+7}

theorem op4c3ba378080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 2168}), 7⟩ s = op4c3ba378080000 s := by
  evaluateScalar op4c3ba378080000
  all_goals try rfl

def op73f0 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+(-16)) else {s with rip := s.rip+2}

theorem op73f0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae (-16), 2⟩ s = op73f0 s := by
  evaluateScalar op73f0
  all_goals try rfl

def op4c8bb370080000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r14 := s.mem.readSize .q (s.regs.rbx+2160)}, rip := s.rip+7}

theorem op4c8bb370080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r14) (.mem {base := some .rbx, disp := 2160}), 7⟩ s = op4c8bb370080000 s := by
  evaluateScalar op4c8bb370080000
  all_goals try rfl

def op4d39f4 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 s.regs.r14 s.flags, rip := s.rip+3}

theorem op4d39f4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r12) (.reg .r14), 3⟩ s = op4d39f4 s := by
  evaluateScalar op4d39f4
  all_goals try rfl

def op724d (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+77) else {s with rip := s.rip+2}

theorem op724d_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b 77, 2⟩ s = op724d s := by
  evaluateScalar op724d
  all_goals try rfl

def op4a8d44b500 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbp+s.regs.r14*4}, rip := s.rip+5}

theorem op4a8d44b500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rax {base := some .rbp, index := some .r14, scale := .s4}, 5⟩ s = op4a8d44b500 s := by
  evaluateScalar op4a8d44b500
  all_goals try rfl

def op4889442408 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rax, rip := s.rip+5}

theorem op4889442408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩ s = op4889442408 s := by
  evaluateScalar op4889442408
  all_goals try rfl

def op48c744241000000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) 0, rip := s.rip+9}

theorem op48c744241000000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 9⟩ s = op48c744241000000000 s := by
  evaluateScalar op48c744241000000000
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

def ope806f5ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2810)}

theorem ope806f5ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-2810)) = true) :
    step ⟨.call (.rel (-2810)), 5⟩ s = ope806f5ffff s := by
  evaluateScalar ope806f5ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4885c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = op4885c0 s := by
  evaluateScalar op4885c0
  all_goals try rfl

def op7523 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+35) else {s with rip := s.rip+2}

theorem op7523_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 35, 2⟩ s = op7523 s := by
  evaluateScalar op7523
  all_goals try rfl

def op49ffc6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r14 := s.regs.r14+1},flags := Flags.inc .q s.regs.r14 s.flags,rip := s.rip+3}

theorem op49ffc6_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.un .inc .q (.reg .r14), 3⟩ s = op49ffc6 s := by
  evaluateScalar op49ffc6
  all_goals try rfl

def op4c89b370080000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+2160) s.regs.r14, rip := s.rip+7}

theorem op4c89b370080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbx, disp := 2160}) (.reg .r14), 7⟩ s = op4c89b370080000 s := by
  evaluateScalar op4c89b370080000
  all_goals try rfl

def op73ce (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+(-50)) else {s with rip := s.rip+2}

theorem op73ce_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae (-50), 2⟩ s = op73ce s := by
  evaluateScalar op73ce
  all_goals try rfl

def op48698b8808000060010000 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rcx := (Value.imulPair .q (s.mem.readSize .q (s.regs.rbx+2184)) 352).1}, flags := Flags.mulFlags (Value.imulOverflow .q (s.mem.readSize .q (s.regs.rbx+2184)) 352) s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+11}

theorem op48698b8808000060010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.imulr .q .rcx (.mem {base := some .rbx, disp := 2184}) (some 352), 11⟩ s = op48698b8808000060010000 s := by
  evaluateScalar op48698b8808000060010000
  all_goals try rfl

def op49038fa0030000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+(s.mem.readSize .q (s.regs.r15+928))}, flags := Flags.add .q s.regs.rcx (s.mem.readSize .q (s.regs.r15+928)) s.flags, rip := s.rip+7}

theorem op49038fa0030000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rcx) (.mem {base := some .r15, disp := 928}), 7⟩ s = op49038fa0030000 s := by
  evaluateScalar op49038fa0030000
  all_goals try rfl

def opeb07 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(7)}

theorem opeb07_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(7)) = true) :
    step ⟨.jmp (.rel 7), 2⟩ s = opeb07 s := by
  evaluateScalar opeb07
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opb801000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 1}, rip := s.rip+5}

theorem opb801000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ s = opb801000000 s := by
  evaluateScalar opb801000000
  all_goals try rfl

def op49894500 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+0) s.regs.rax, rip := s.rip+4}

theorem op49894500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩ s = op49894500 s := by
  evaluateScalar op49894500
  all_goals try rfl

def op49894d08 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+8) s.regs.rcx, rip := s.rip+4}

theorem op49894d08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13, disp := 8}) (.reg .rcx), 4⟩ s = op49894d08 s := by
  evaluateScalar op49894d08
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
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

end Quic.PeerStream.X86_64
