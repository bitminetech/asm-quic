import Proofs.QuicStreamFreeX86Decode

namespace Quic.StreamFree.X86_64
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

def op488b06 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsi+0)}, rip := s.rip+3}

theorem op488b06_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ s = op488b06 s := by
  evaluateScalar op488b06
  all_goals try rfl

def op498d2c07 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.r15 + s.regs.rax}, rip := s.rip+4}

theorem op498d2c07_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rbp {base := some .r15, index := some .rax}, 4⟩ s = op498d2c07 s := by
  evaluateScalar op498d2c07
  all_goals try rfl

def op4889ee (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp}, rip := s.rip+3}

theorem op4889ee_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ s = op4889ee s := by
  evaluateScalar op4889ee
  all_goals try rfl

def op4883c608 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+8}, flags := Flags.add .q s.regs.rsi 8 s.flags, rip := s.rip+4}

theorem op4883c608_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩ s = op4883c608 s := by
  evaluateScalar op4883c608
  all_goals try rfl

def op498dbf90030000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15 + 912}, rip := s.rip+7}

theorem op498dbf90030000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .r15, disp := 912}, 7⟩ s = op498dbf90030000 s := by
  evaluateScalar op498dbf90030000
  all_goals try rfl

def op488d542428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 40}, rip := s.rip+5}

theorem op488d542428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ s = op488d542428 s := by
  evaluateScalar op488d542428
  all_goals try rfl

def ope8304effff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-45520)}

theorem ope8304effff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-45520)) = true) :
    step ⟨.call (.rel (-45520)), 5⟩ s = ope8304effff s := by
  evaluateScalar ope8304effff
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

def op4989c4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rax}, rip := s.rip+3}

theorem op4989c4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩ s = op4989c4 s := by
  evaluateScalar op4989c4
  all_goals try rfl

def op488b7d48 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rbp+72)}, rip := s.rip+4}

theorem op488b7d48_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 72}), 4⟩ s = op488b7d48 s := by
  evaluateScalar op488b7d48
  all_goals try rfl

def op4885ff (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rdi s.undefBit.1 s.flags, rip := s.rip+3}

theorem op4885ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩ s = op4885ff s := by
  evaluateScalar op4885ff
  all_goals try rfl

def op741c (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+28) else {s with rip := s.rip+2}

theorem op741c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 28, 2⟩ s = op741c s := by
  evaluateScalar op741c
  all_goals try rfl

def op498b043f (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+s.regs.rdi+0)}, rip := s.rip+4}

theorem op498b043f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .r15, index := some .rdi}), 4⟩ s = op498b043f s := by
  evaluateScalar op498b043f
  all_goals try rfl

def op48894548 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+72) s.regs.rax, rip := s.rip+4}

theorem op48894548_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbp, disp := 72}) (.reg .rax), 4⟩ s = op48894548 s := by
  evaluateScalar op48894548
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

def ope88148ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-46975)}

theorem ope88148ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-46975)) = true) :
    step ⟨.call (.rel (-46975)), 5⟩ s = ope88148ffff s := by
  evaluateScalar ope88148ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opebdb (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(-37)}

theorem opebdb_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(-37)) = true) :
    step ⟨.jmp (.rel (-37)), 2⟩ s = opebdb s := by
  evaluateScalar opebdb
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488bbd30010000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rbp+304)}, rip := s.rip+7}

theorem op488bbd30010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 304}), 7⟩ s = op488bbd30010000 s := by
  evaluateScalar op488bbd30010000
  all_goals try rfl

def op741f (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+31) else {s with rip := s.rip+2}

theorem op741f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 31, 2⟩ s = op741f s := by
  evaluateScalar op741f
  all_goals try rfl

def op48898530010000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+304) s.regs.rax, rip := s.rip+7}

theorem op48898530010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbp, disp := 304}) (.reg .rax), 7⟩ s = op48898530010000 s := by
  evaluateScalar op48898530010000
  all_goals try rfl

def ope85648ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-47018)}

theorem ope85648ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-47018)) = true) :
    step ⟨.call (.rel (-47018)), 5⟩ s = ope85648ffff s := by
  evaluateScalar ope85648ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opebd5 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(-43)}

theorem opebd5_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(-43)) = true) :
    step ⟨.jmp (.rel (-43)), 2⟩ s = opebd5 s := by
  evaluateScalar opebd5
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4889e8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbp}, rip := s.rip+3}

theorem op4889e8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩ s = op4889e8 s := by
  evaluateScalar op4889e8
  all_goals try rfl

def op4c29f8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r15}, flags := Flags.sub .q s.regs.rax s.regs.r15 s.flags, rip := s.rip+3}

theorem op4c29f8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩ s = op4c29f8 s := by
  evaluateScalar op4c29f8
  all_goals try rfl

def op4889442420 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rax, rip := s.rip+5}

theorem op4889442420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ s = op4889442420 s := by
  evaluateScalar op4889442420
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

def ope8f34dffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-45581)}

theorem ope8f34dffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-45581)) = true) :
    step ⟨.call (.rel (-45581)), 5⟩ s = ope8f34dffff s := by
  evaluateScalar ope8f34dffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4c8b6c2428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5}

theorem op4c8b6c2428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩ s = op4c8b6c2428 s := by
  evaluateScalar op4c8b6c2428
  all_goals try rfl

def op498b842488080000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r12+2184)}, rip := s.rip+8}

theorem op498b842488080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 2184}), 8⟩ s = op498b842488080000 s := by
  evaluateScalar op498b842488080000
  all_goals try rfl

def op4c39e8 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.r13 s.flags, rip := s.rip+3}

theorem op4c39e8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .r13), 3⟩ s = op4c39e8 s := by
  evaluateScalar op4c39e8
  all_goals try rfl

def op750e (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+14) else {s with rip := s.rip+2}

theorem op750e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 14, 2⟩ s = op750e s := by
  evaluateScalar op750e
  all_goals try rfl

def op488b4d18 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbp+24)}, rip := s.rip+4}

theorem op488b4d18_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 24}), 4⟩ s = op488b4d18 s := by
  evaluateScalar op488b4d18
  all_goals try rfl

def op49898c2488080000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+2184) s.regs.rcx, rip := s.rip+8}

theorem op49898c2488080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r12, disp := 2184}) (.reg .rcx), 8⟩ s = op49898c2488080000 s := by
  evaluateScalar op49898c2488080000
  all_goals try rfl

def opeb43 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(67)}

theorem opeb43_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(67)) = true) :
    step ⟨.jmp (.rel 67), 2⟩ s = opeb43 s := by
  evaluateScalar opeb43
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4883f8ff (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (-1) s.flags, rip := s.rip+4}

theorem op4883f8ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ s = op4883f8ff s := by
  evaluateScalar op4883f8ff
  all_goals try rfl

def op743d (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+61) else {s with rip := s.rip+2}

theorem op743d_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 61, 2⟩ s = op743d s := by
  evaluateScalar op743d
  all_goals try rfl

def op4889c7 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax}, rip := s.rip+3}

theorem op4889c7_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ s = op4889c7 s := by
  evaluateScalar op4889c7
  all_goals try rfl

def op48897c2420 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rdi, rip := s.rip+5}

theorem op48897c2420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ s = op48897c2420 s := by
  evaluateScalar op48897c2420
  all_goals try rfl

def ope88f4dffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-45681)}

theorem ope88f4dffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-45681)) = true) :
    step ⟨.call (.rel (-45681)), 5⟩ s = ope88f4dffff s := by
  evaluateScalar ope88f4dffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b4818 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rax+24)}, rip := s.rip+4}

theorem op488b4818_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 24}), 4⟩ s = op488b4818 s := by
  evaluateScalar op488b4818
  all_goals try rfl

def op4c39e9 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.r13 s.flags, rip := s.rip+3}

theorem op4c39e9_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.reg .r13), 3⟩ s = op4c39e9 s := by
  evaluateScalar op4c39e9
  all_goals try rfl

def op7405 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+5) else {s with rip := s.rip+2}

theorem op7405_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 5, 2⟩ s = op7405 s := by
  evaluateScalar op7405
  all_goals try rfl

def op4889c8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rcx}, rip := s.rip+3}

theorem op4889c8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩ s = op4889c8 s := by
  evaluateScalar op4889c8
  all_goals try rfl

def opebc5 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+(-59)}

theorem opebc5_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+2+(-59)) = true) :
    step ⟨.jmp (.rel (-59)), 2⟩ s = opebc5 s := by
  evaluateScalar opebc5
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48894818 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+24) s.regs.rcx, rip := s.rip+4}

theorem op48894818_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rax, disp := 24}) (.reg .rcx), 4⟩ s = op48894818 s := by
  evaluateScalar op48894818
  all_goals try rfl

def opc7450400000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rbp+4) 0, rip := s.rip+7}

theorem opc7450400000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.mem {base := some .rbp, disp := 4}) (.imm 0), 7⟩ s = opc7450400000000 s := by
  evaluateScalar opc7450400000000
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

end Quic.StreamFree.X86_64
