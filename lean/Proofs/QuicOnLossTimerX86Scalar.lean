import Proofs.QuicV3X86_64Width
import Proofs.QuicOnLossTimerX86Decode

namespace Quic.OnLossTimer.X86_64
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

open Quic.V3.X86_64 (shifted shiftStep)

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

def op4983ccff (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r12 := (s.regs.r12 ||| (-1#64))}, flags := Flags.logic .q (s.regs.r12 ||| (-1#64)) s.undefBit.1 s.flags,rip := s.rip+4}

theorem op4983ccff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .or .q (.reg .r12) (.imm (-1)), 4⟩ s = op4983ccff s := by
  evaluateScalar op4983ccff
  all_goals try rfl

def op31ed (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rbp := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31ed_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩ s = op31ed s := by
  evaluateScalar op31ed
  all_goals try rfl

def op48896c2430 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rbp, rip := s.rip+5}

theorem op48896c2430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rbp), 5⟩ s = op48896c2430 s := by
  evaluateScalar op48896c2430
  all_goals try rfl

def op488d7c2430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp + 48}, rip := s.rip+5}

theorem op488d7c2430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ s = op488d7c2430 s := by
  evaluateScalar op488d7c2430
  all_goals try rfl

def op488d742438 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 56}, rip := s.rip+5}

theorem op488d742438_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩ s = op488d742438 s := by
  evaluateScalar op488d742438
  all_goals try rfl

def ope83fe8ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-6081)}

theorem ope83fe8ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-6081)) = true) :
    step ⟨.call (.rel (-6081)), 5⟩ s = ope83fe8ffff s := by
  evaluateScalar ope83fe8ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b442438 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+56)}, rip := s.rip+5}

theorem op488b442438_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩ s = op488b442438 s := by
  evaluateScalar op488b442438
  all_goals try rfl

def op488d0403 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbx + s.regs.rax}, rip := s.rip+4}

theorem op488d0403_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩ s = op488d0403 s := by
  evaluateScalar op488d0403
  all_goals try rfl

def op488b4838 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rax+56)}, rip := s.rip+4}

theorem op488b4838_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 56}), 4⟩ s = op488b4838 s := by
  evaluateScalar op488b4838
  all_goals try rfl

def op4c39e1 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.r12 s.flags, rip := s.rip+3}

theorem op4c39e1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩ s = op4c39e1 s := by
  evaluateScalar op4c39e1
  all_goals try rfl

def op7306 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+6) else {s with rip := s.rip+2}

theorem op7306_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ae 6, 2⟩ s = op7306 s := by
  evaluateScalar op7306
  all_goals try rfl

def op4989cc (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rcx}, rip := s.rip+3}

theorem op4989cc_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩ s = op4989cc s := by
  evaluateScalar op4989cc
  all_goals try rfl

def op4989ed (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rbp}, rip := s.rip+3}

theorem op4989ed_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩ s = op4989ed s := by
  evaluateScalar op4989ed
  all_goals try rfl

def op48ffc5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+1},flags := Flags.inc .q s.regs.rbp s.flags,rip := s.rip+3}

theorem op48ffc5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.un .inc .q (.reg .rbp), 3⟩ s = op48ffc5 s := by
  evaluateScalar op48ffc5
  all_goals try rfl

def op4883fd03 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 3 s.flags, rip := s.rip+4}

theorem op4883fd03_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rbp) (.imm 3), 4⟩ s = op4883fd03 s := by
  evaluateScalar op4883fd03
  all_goals try rfl

def op72cb (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+(-53)) else {s with rip := s.rip+2}

theorem op72cb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b (-53), 2⟩ s = op72cb s := by
  evaluateScalar op72cb
  all_goals try rfl

def op4983fcff (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 (-1) s.flags, rip := s.rip+4}

theorem op4983fcff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩ s = op4983fcff s := by
  evaluateScalar op4983fcff
  all_goals try rfl

def op7447 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+71) else {s with rip := s.rip+2}

theorem op7447_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 71, 2⟩ s = op7447 s := by
  evaluateScalar op7447
  all_goals try rfl

def op4889d8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbx}, rip := s.rip+3}

theorem op4889d8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩ s = op4889d8 s := by
  evaluateScalar op4889d8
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

def op4c896c2428 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.r13, rip := s.rip+5}

theorem op4c896c2428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r13), 5⟩ s = op4c896c2428 s := by
  evaluateScalar op4c896c2428
  all_goals try rfl

def op4c89ff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15}, rip := s.rip+3}

theorem op4c89ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ s = op4c89ff s := by
  evaluateScalar op4c89ff
  all_goals try rfl

def op488d742420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 32}, rip := s.rip+5}

theorem op488d742420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ s = op488d742420 s := by
  evaluateScalar op488d742420
  all_goals try rfl

def ope84bfaffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-1461)}

theorem ope84bfaffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-1461)) = true) :
    step ⟨.call (.rel (-1461)), 5⟩ s = ope84bfaffff s := by
  evaluateScalar ope84bfaffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488dbb98080000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx + 2200}, rip := s.rip+7}

theorem op488dbb98080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rbx, disp := 2200}, 7⟩ s = op488dbb98080000 s := by
  evaluateScalar op488dbb98080000
  all_goals try rfl

def op488bb390080000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rbx+2192)}, rip := s.rip+7}

theorem op488bb390080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 2192}), 7⟩ s = op488bb390080000 s := by
  evaluateScalar op488bb390080000
  all_goals try rfl

def op4c01fe (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+s.regs.r15}, flags := Flags.add .q s.regs.rsi s.regs.r15 s.flags, rip := s.rip+3}

theorem op4c01fe_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩ s = op4c01fe s := by
  evaluateScalar op4c01fe
  all_goals try rfl

def ope8f5f1ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-3595)}

theorem ope8f5f1ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-3595)) = true) :
    step ⟨.call (.rel (-3595)), 5⟩ s = ope8f5f1ffff s := by
  evaluateScalar ope8f5f1ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4889df (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx}, rip := s.rip+3}

theorem op4889df_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ s = op4889df s := by
  evaluateScalar op4889df
  all_goals try rfl

def op498db7d0000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r15 + 208}, rip := s.rip+7}

theorem op498db7d0000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩ s = op498db7d0000000 s := by
  evaluateScalar op498db7d0000000
  all_goals try rfl

def ope8a6fdffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-602)}

theorem ope8a6fdffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-602)) = true) :
    step ⟨.call (.rel (-602)), 5⟩ s = ope8a6fdffff s := by
  evaluateScalar ope8a6fdffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def ope961010000 (s : Cpu) : Cpu :=
  {s with rip := s.rip+5+(353)}

theorem ope961010000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(353)) = true) :
    step ⟨.jmp (.rel 353), 5⟩ s = ope961010000 s := by
  evaluateScalar ope961010000
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op49c7c5ffffffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := (-1)}, rip := s.rip+7}

theorem op49c7c5ffffffff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.imm (-1)), 7⟩ s = op49c7c5ffffffff s := by
  evaluateScalar op49c7c5ffffffff
  all_goals try rfl

def op4889ee (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp}, rip := s.rip+3}

theorem op4889ee_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ s = op4889ee s := by
  evaluateScalar op4889ee
  all_goals try rfl

def op4889742430 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rsi, rip := s.rip+5}

theorem op4889742430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rsi), 5⟩ s = op4889742430 s := by
  evaluateScalar op4889742430
  all_goals try rfl

def ope8b1e7ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-6223)}

theorem ope8b1e7ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-6223)) = true) :
    step ⟨.call (.rel (-6223)), 5⟩ s = ope8b1e7ffff s := by
  evaluateScalar ope8b1e7ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48890424 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+0) s.regs.rax, rip := s.rip+4}

theorem op48890424_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ s = op48890424 s := by
  evaluateScalar op48890424
  all_goals try rfl

def op4883b8e801000000 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rax+488)) (Value.trunc .q 0) s.flags, rip := s.rip+8}

theorem op4883b8e801000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rax, disp := 488}) (.imm 0), 8⟩ s = op4883b8e801000000 s := by
  evaluateScalar op4883b8e801000000
  all_goals try rfl

def op745f (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+95) else {s with rip := s.rip+2}

theorem op745f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 95, 2⟩ s = op745f s := by
  evaluateScalar op745f
  all_goals try rfl

def op4883fd02 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 2 s.flags, rip := s.rip+4}

theorem op4883fd02_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩ s = op4883fd02 s := by
  evaluateScalar op4883fd02
  all_goals try rfl

def op750a (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+10) else {s with rip := s.rip+2}

theorem op750a_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 10, 2⟩ s = op750a s := by
  evaluateScalar op750a
  all_goals try rfl

def op48f7434808000000 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rbx+72)) &&& 8) s.undefBit.1 s.flags, rip := s.rip+8}

theorem op48f7434808000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩ s = op48f7434808000000 s := by
  evaluateScalar op48f7434808000000
  all_goals try rfl

def op744f (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+79) else {s with rip := s.rip+2}

theorem op744f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 79, 2⟩ s = op744f s := by
  evaluateScalar op744f
  all_goals try rfl

def op4889742420 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rsi, rip := s.rip+5}

theorem op4889742420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ s = op4889742420 s := by
  evaluateScalar op4889742420
  all_goals try rfl

def op488d542428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 40}, rip := s.rip+5}

theorem op488d542428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ s = op488d542428 s := by
  evaluateScalar op488d542428
  all_goals try rfl

def ope8b0e8ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-5968)}

theorem ope8b0e8ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-5968)) = true) :
    step ⟨.call (.rel (-5968)), 5⟩ s = ope8b0e8ffff s := by
  evaluateScalar ope8b0e8ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op4885c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem op4885c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = op4885c0 s := by
  evaluateScalar op4885c0
  all_goals try rfl

def op7507 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+7) else {s with rip := s.rip+2}

theorem op7507_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 7, 2⟩ s = op7507 s := by
  evaluateScalar op7507
  all_goals try rfl

def op488b442428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5}

theorem op488b442428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ s = op488b442428 s := by
  evaluateScalar op488b442428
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

def op48c7c0ffffffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (-1)}, rip := s.rip+7}

theorem op48c7c0ffffffff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩ s = op48c7c0ffffffff s := by
  evaluateScalar op48c7c0ffffffff
  all_goals try rfl

def op488b0c24 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+0)}, rip := s.rip+4}

theorem op488b0c24_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ s = op488b0c24 s := by
  evaluateScalar op488b0c24
  all_goals try rfl

def op48034140 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+(s.mem.readSize .q (s.regs.rcx+64))}, flags := Flags.add .q s.regs.rax (s.mem.readSize .q (s.regs.rcx+64)) s.flags, rip := s.rip+4}

theorem op48034140_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx, disp := 64}), 4⟩ s = op48034140 s := by
  evaluateScalar op48034140
  all_goals try rfl

def op7206 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+6) else {s with rip := s.rip+2}

theorem op7206_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b 6, 2⟩ s = op7206 s := by
  evaluateScalar op7206
  all_goals try rfl

def op4883f8ff (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (-1) s.flags, rip := s.rip+4}

theorem op4883f8ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ s = op4883f8ff s := by
  evaluateScalar op4883f8ff
  all_goals try rfl

def op48c7c0feffffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (-2)}, rip := s.rip+7}

theorem op48c7c0feffffff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.imm (-2)), 7⟩ s = op48c7c0feffffff s := by
  evaluateScalar op48c7c0feffffff
  all_goals try rfl

def op4c39e0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags, rip := s.rip+3}

theorem op4c39e0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.reg .r12), 3⟩ s = op4c39e0 s := by
  evaluateScalar op4c39e0
  all_goals try rfl

def op4989c4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rax}, rip := s.rip+3}

theorem op4989c4_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩ s = op4989c4 s := by
  evaluateScalar op4989c4
  all_goals try rfl

def op0f8266ffffff (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+(-154)) else {s with rip := s.rip+6}

theorem op0f8266ffffff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .b (-154), 6⟩ s = op0f8266ffffff s := by
  evaluateScalar op0f8266ffffff
  all_goals try rfl

def op4983fdff (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r13 (-1) s.flags, rip := s.rip+4}

theorem op4983fdff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r13) (.imm (-1)), 4⟩ s = op4983fdff s := by
  evaluateScalar op4983fdff
  all_goals try rfl

def op753b (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+59) else {s with rip := s.rip+2}

theorem op753b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 59, 2⟩ s = op753b s := by
  evaluateScalar op753b
  all_goals try rfl

def op41bd00000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := 0}, rip := s.rip+6}

theorem op41bd00000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .r13) (.imm 0), 6⟩ s = op41bd00000000 s := by
  evaluateScalar op41bd00000000
  all_goals try rfl

def opbe01000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 1}, rip := s.rip+5}

theorem opbe01000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ s = opbe01000000 s := by
  evaluateScalar opbe01000000
  all_goals try rfl

def ope809e7ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-6391)}

theorem ope809e7ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-6391)) = true) :
    step ⟨.call (.rel (-6391)), 5⟩ s = ope809e7ffff s := by
  evaluateScalar ope809e7ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b08 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rax+0)}, rip := s.rip+3}

theorem op488b08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rax}), 3⟩ s = op488b08 s := by
  evaluateScalar op488b08
  all_goals try rfl

def opf6c102 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((Value.trunc .b s.regs.rcx) &&& 2#64) s.undefBit.1 s.flags,rip := s.rip+3}

theorem opf6c102_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .b (.reg .rcx) (.imm 2), 3⟩ s = opf6c102 s := by
  evaluateScalar opf6c102
  all_goals try rfl

def op740b (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+11) else {s with rip := s.rip+2}

theorem op740b_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 11, 2⟩ s = op740b s := by
  evaluateScalar op740b
  all_goals try rfl

def opf6c104 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b ((Value.trunc .b s.regs.rcx) &&& 4#64) s.undefBit.1 s.flags,rip := s.rip+3}

theorem opf6c104_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .b (.reg .rcx) (.imm 4), 3⟩ s = opf6c104 s := by
  evaluateScalar opf6c104
  all_goals try rfl

def op7506 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+6) else {s with rip := s.rip+2}

theorem op7506_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 6, 2⟩ s = op7506 s := by
  evaluateScalar op7506
  all_goals try rfl

def op41bd01000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := 1}, rip := s.rip+6}

theorem op41bd01000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .r13) (.imm 1), 6⟩ s = op41bd01000000 s := by
  evaluateScalar op41bd01000000
  all_goals try rfl

def op4c896c2430 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.r13, rip := s.rip+5}

theorem op4c896c2430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r13), 5⟩ s = op4c896c2430 s := by
  evaluateScalar op4c896c2430
  all_goals try rfl

def ope8d9e6ffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-6439)}

theorem ope8d9e6ffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-6439)) = true) :
    step ⟨.call (.rel (-6439)), 5⟩ s = ope8d9e6ffff s := by
  evaluateScalar ope8d9e6ffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48830808 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.rax ((s.mem.readSize .q s.regs.rax) ||| 8), flags := Flags.logic .q ((s.mem.readSize .q s.regs.rax) ||| 8) s.undefBit.1 s.flags,rip := s.rip+4}

theorem op48830808_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .or .q (.mem {base := some .rax}) (.imm 8), 4⟩ s = op48830808 s := by
  evaluateScalar op48830808
  all_goals try rfl

def op4983fd02 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r13 2 s.flags, rip := s.rip+4}

theorem op4983fd02_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r13) (.imm 2), 4⟩ s = op4983fd02 s := by
  evaluateScalar op4983fd02
  all_goals try rfl

def op7432 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+50) else {s with rip := s.rip+2}

theorem op7432_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 50, 2⟩ s = op7432 s := by
  evaluateScalar op7432
  all_goals try rfl

def op488d542430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 48}, rip := s.rip+5}

theorem op488d542430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ s = op488d542430 s := by
  evaluateScalar op488d542430
  all_goals try rfl

def ope840000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(64)}

theorem ope840000000_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(64)) = true) :
    step ⟨.call (.rel 64), 5⟩ s = ope840000000 s := by
  evaluateScalar ope840000000
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b442430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+48)}, rip := s.rip+5}

theorem op488b442430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩ s = op488b442430 s := by
  evaluateScalar op488b442430
  all_goals try rfl

def op48898180010000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rcx+384) s.regs.rax, rip := s.rip+7}

theorem op48898180010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rcx, disp := 384}) (.reg .rax), 7⟩ s = op48898180010000 s := by
  evaluateScalar op48898180010000
  all_goals try rfl

def op4883bbf8080000ff (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+2296)) (Value.trunc .q (-1)) s.flags, rip := s.rip+8}

theorem op4883bbf8080000ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 2296}) (.imm (-1)), 8⟩ s = op4883bbf8080000ff s := by
  evaluateScalar op4883bbf8080000ff
  all_goals try rfl

def op7407 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+7) else {s with rip := s.rip+2}

theorem op7407_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 7, 2⟩ s = op7407 s := by
  evaluateScalar op7407
  all_goals try rfl

def op48ff83f8080000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+2296) ((s.mem.readSize .q (s.regs.rbx+2296))+1), flags := Flags.inc .q (s.mem.readSize .q (s.regs.rbx+2296)) s.flags, rip := s.rip+7}

theorem op48ff83f8080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.un .inc .q (.mem {base := some .rbx, disp := 2296}), 7⟩ s = op48ff83f8080000 s := by
  evaluateScalar op48ff83f8080000
  all_goals try rfl

def ope840fcffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-960)}

theorem ope840fcffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-960)) = true) :
    step ⟨.call (.rel (-960)), 5⟩ s = ope840fcffff s := by
  evaluateScalar ope840fcffff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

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

end Quic.OnLossTimer.X86_64
