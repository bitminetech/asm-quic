import Proofs.QuicOnOpenStreamX86Decode

namespace Quic.OnOpenStream.X86_64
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

def op4883ec48 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-72}, flags := Flags.sub .q s.regs.rsp 72 s.flags, rip := s.rip+4}

theorem op4883ec48_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ s = op4883ec48 s := by
  evaluateScalar op4883ec48
  all_goals try rfl

def op48893c24 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+0) s.regs.rdi, rip := s.rip+4}

theorem op48893c24_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ s = op48893c24 s := by
  evaluateScalar op48893c24
  all_goals try rfl

def op4889f3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rsi}, rip := s.rip+3}

theorem op4889f3_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩ s = op4889f3 s := by
  evaluateScalar op4889f3
  all_goals try rfl

def op4889d5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rdx}, rip := s.rip+3}

theorem op4889d5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩ s = op4889d5 s := by
  evaluateScalar op4889d5
  all_goals try rfl

def op488d7710 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rdi + 16}, rip := s.rip+4}

theorem op488d7710_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rdi, disp := 16}, 4⟩ s = op488d7710 s := by
  evaluateScalar op488d7710
  all_goals try rfl

def op4889df (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx}, rip := s.rip+3}

theorem op4889df_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ s = op4889df s := by
  evaluateScalar op4889df
  all_goals try rfl

def op488d542408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 8}, rip := s.rip+5}

theorem op488d542408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩ s = op488d542408 s := by
  evaluateScalar op488d542408
  all_goals try rfl

def ope84f4affff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-46513)}

theorem ope84f4affff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-46513)) = true) :
    step ⟨.call (.rel (-46513)), 5⟩ s = ope84f4affff s := by
  evaluateScalar ope84f4affff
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

def op7441 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+65) else {s with rip := s.rip+2}

theorem op7441_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 65, 2⟩ s = op7441 s := by
  evaluateScalar op7441
  all_goals try rfl

def op48837c030802 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+s.regs.rax+8)) 2 s.flags,rip := s.rip+6}

theorem op48837c030802_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rbx, index := some .rax, disp := 8}) (.imm 2), 6⟩ s = op48837c030802 s := by
  evaluateScalar op48837c030802
  all_goals try rfl

def op7539 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+57) else {s with rip := s.rip+2}

theorem op7539_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 57, 2⟩ s = op7539 s := by
  evaluateScalar op7539
  all_goals try rfl

def op48c7c0ffffffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (-1)}, rip := s.rip+7}

theorem op48c7c0ffffffff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩ s = op48c7c0ffffffff s := by
  evaluateScalar op48c7c0ffffffff
  all_goals try rfl

def op4889442410 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rax, rip := s.rip+5}

theorem op4889442410_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩ s = op4889442410 s := by
  evaluateScalar op4889442410
  all_goals try rfl

def op488b0c24 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+0)}, rip := s.rip+4}

theorem op488b0c24_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ s = op488b0c24 s := by
  evaluateScalar op488b0c24
  all_goals try rfl

def op488b4918 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rcx+24)}, rip := s.rip+4}

theorem op488b4918_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx, disp := 24}), 4⟩ s = op488b4918 s := by
  evaluateScalar op488b4918
  all_goals try rfl

def op48894c2418 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.rcx, rip := s.rip+5}

theorem op48894c2418_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩ s = op48894c2418 s := by
  evaluateScalar op48894c2418
  all_goals try rfl

def op488d742408 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 8}, rip := s.rip+5}

theorem op488d742408_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩ s = op488d742408 s := by
  evaluateScalar op488d742408
  all_goals try rfl

def ope8b7fcffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-841)}

theorem ope8b7fcffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-841)) = true) :
    step ⟨.call (.rel (-841)), 5⟩ s = ope8b7fcffff s := by
  evaluateScalar ope8b7fcffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op85c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags, rip := s.rip+2}

theorem op85c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ s = op85c0 s := by
  evaluateScalar op85c0
  all_goals try rfl

def op750f (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+15) else {s with rip := s.rip+2}

theorem op750f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 15, 2⟩ s = op750f s := by
  evaluateScalar op750f
  all_goals try rfl

def ope826ffffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-218)}

theorem ope826ffffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-218)) = true) :
    step ⟨.call (.rel (-218)), 5⟩ s = ope826ffffff s := by
  evaluateScalar ope826ffffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opeb49 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(73)}

theorem opeb49_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(73)) = true) :
    step ⟨.jmp (.rel 73), 2⟩ s = opeb49 s := by
  evaluateScalar opeb49
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opbf06000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := 6}, rip := s.rip+5}

theorem opbf06000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rdi) (.imm 6), 5⟩ s = opbf06000000 s := by
  evaluateScalar opbf06000000
  all_goals try rfl

def opbe28000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 40}, rip := s.rip+5}

theorem opbe28000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rsi) (.imm 40), 5⟩ s = opbe28000000 s := by
  evaluateScalar opbe28000000
  all_goals try rfl

def op48897c2420 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rdi, rip := s.rip+5}

theorem op48897c2420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ s = op48897c2420 s := by
  evaluateScalar op48897c2420
  all_goals try rfl

def op4889742428 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rsi, rip := s.rip+5}

theorem op4889742428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩ s = op4889742428 s := by
  evaluateScalar op4889742428
  all_goals try rfl

def op4889ef (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp}, rip := s.rip+3}

theorem op4889ef_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ s = op4889ef s := by
  evaluateScalar op4889ef
  all_goals try rfl

def op488d742420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 32}, rip := s.rip+5}

theorem op488d742420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ s = op488d742420 s := by
  evaluateScalar op488d742420
  all_goals try rfl

def op488d542430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 48}, rip := s.rip+5}

theorem op488d542430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ s = op488d542430 s := by
  evaluateScalar op488d542430
  all_goals try rfl

def ope81e49ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-46818)}

theorem ope81e49ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-46818)) = true) :
    step ⟨.call (.rel (-46818)), 5⟩ s = ope81e49ffff s := by
  evaluateScalar ope81e49ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op751e (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+30) else {s with rip := s.rip+2}

theorem op751e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 30, 2⟩ s = op751e s := by
  evaluateScalar op751e
  all_goals try rfl

def op488b442430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+48)}, rip := s.rip+5}

theorem op488b442430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩ s = op488b442430 s := by
  evaluateScalar op488b442430
  all_goals try rfl

def op4801e8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.rbp}, flags := Flags.add .q s.regs.rax s.regs.rbp s.flags, rip := s.rip+3}

theorem op4801e8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.reg .rbp), 3⟩ s = op4801e8 s := by
  evaluateScalar op4801e8
  all_goals try rfl

def op488b5110 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rcx+16)}, rip := s.rip+4}

theorem op488b5110_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 16}), 4⟩ s = op488b5110 s := by
  evaluateScalar op488b5110
  all_goals try rfl

def op48895018 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+24) s.regs.rdx, rip := s.rip+4}

theorem op48895018_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rax, disp := 24}) (.reg .rdx), 4⟩ s = op48895018 s := by
  evaluateScalar op48895018
  all_goals try rfl

def op488b5118 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rcx+24)}, rip := s.rip+4}

theorem op488b5118_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 24}), 4⟩ s = op488b5118 s := by
  evaluateScalar op488b5118
  all_goals try rfl

def op48895020 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+32) s.regs.rdx, rip := s.rip+4}

theorem op48895020_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rax, disp := 32}) (.reg .rdx), 4⟩ s = op48895020 s := by
  evaluateScalar op48895020
  all_goals try rfl

def op31c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = op31c0 s := by
  evaluateScalar op31c0
  all_goals try rfl

def op4883c448 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+72}, flags := Flags.add .q s.regs.rsp 72 s.flags, rip := s.rip+4}

theorem op4883c448_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ s = op4883c448 s := by
  evaluateScalar op4883c448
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

end Quic.OnOpenStream.X86_64
