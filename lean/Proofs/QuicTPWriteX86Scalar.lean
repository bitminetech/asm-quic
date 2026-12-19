import Proofs.QuicV3X86_64Width
import Proofs.QuicTPWriteX86Decode

namespace Quic.TPWrite.X86_64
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

def op4883ec68 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-104}, flags := Flags.sub .q s.regs.rsp 104 s.flags, rip := s.rip+4}

theorem op4883ec68_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩ s = op4883ec68 s := by
  evaluateScalar op4883ec68
  all_goals try rfl

def op4989fc (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi}, rip := s.rip+3}

theorem op4989fc_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ s = op4989fc s := by
  evaluateScalar op4989fc
  all_goals try rfl

def op4889f3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rsi}, rip := s.rip+3}

theorem op4889f3_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩ s = op4889f3 s := by
  evaluateScalar op4889f3
  all_goals try rfl

def op4989d5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rdx}, rip := s.rip+3}

theorem op4989d5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩ s = op4989d5 s := by
  evaluateScalar op4989d5
  all_goals try rfl

def op488d7a08 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdx + 8}, rip := s.rip+4}

theorem op488d7a08_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rdx, disp := 8}, 4⟩ s = op488d7a08 s := by
  evaluateScalar op488d7a08
  all_goals try rfl

def op48c744243011000000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) 17, rip := s.rip+9}

theorem op48c744243011000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 17), 9⟩ s = op48c744243011000000 s := by
  evaluateScalar op48c744243011000000
  all_goals try rfl

def opbe01000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 1}, rip := s.rip+5}

theorem opbe01000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ s = opbe01000000 s := by
  evaluateScalar opbe01000000
  all_goals try rfl

def op498b542450 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.r12+80)}, rip := s.rip+5}

theorem op498b542450_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 80}), 5⟩ s = op498b542450 s := by
  evaluateScalar op498b542450
  all_goals try rfl

def op48897c2438 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rdi, rip := s.rip+5}

theorem op48897c2438_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩ s = op48897c2438 s := by
  evaluateScalar op48897c2438
  all_goals try rfl

def op4889742420 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rsi, rip := s.rip+5}

theorem op4889742420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ s = op4889742420 s := by
  evaluateScalar op4889742420
  all_goals try rfl

def op4889542428 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rdx, rip := s.rip+5}

theorem op4889542428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ s = op4889542428 s := by
  evaluateScalar op4889542428
  all_goals try rfl

def op488d7c2420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp + 32}, rip := s.rip+5}

theorem op488d7c2420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ s = op488d7c2420 s := by
  evaluateScalar op488d7c2420
  all_goals try rfl

def op488d742428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 40}, rip := s.rip+5}

theorem op488d742428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ s = op488d742428 s := by
  evaluateScalar op488d742428
  all_goals try rfl

def op488d542430 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 48}, rip := s.rip+5}

theorem op488d542430_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ s = op488d542430 s := by
  evaluateScalar op488d542430
  all_goals try rfl

def op488d4c2440 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp + 64}, rip := s.rip+5}

theorem op488d4c2440_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩ s = op488d4c2440 s := by
  evaluateScalar op488d4c2440
  all_goals try rfl

def ope86efeffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-402)}

theorem ope86efeffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-402)) = true) :
    step ⟨.call (.rel (-402)), 5⟩ s = ope86efeffff s := by
  evaluateScalar ope86efeffff
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op85c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags, rip := s.rip+2}

theorem op85c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ s = op85c0 s := by
  evaluateScalar op85c0
  all_goals try rfl

def op7402 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem op7402_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 2, 2⟩ s = op7402 s := by
  evaluateScalar op7402
  all_goals try rfl

def op488b7c2438 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+56)}, rip := s.rip+5}

theorem op488b7c2438_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩ s = op488b7c2438 s := by
  evaluateScalar op488b7c2438
  all_goals try rfl

def op488d742448 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp + 72}, rip := s.rip+5}

theorem op488d742448_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩ s = op488d742448 s := by
  evaluateScalar op488d742448
  all_goals try rfl

def op488b542440 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+64)}, rip := s.rip+5}

theorem op488b542440_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ s = op488b542440 s := by
  evaluateScalar op488b542440
  all_goals try rfl

def op4889d1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3}

theorem op4889d1_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op4889d1 s := by
  evaluateScalar op4889d1
  all_goals try rfl

def op4889f8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip+3}

theorem op4889f8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = op4889f8 s := by
  evaluateScalar op4889f8
  all_goals try rfl

def op4889c7 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax}, rip := s.rip+3}

theorem op4889c7_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ s = op4889c7 s := by
  evaluateScalar op4889c7
  all_goals try rfl

def opbe03000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 3}, rip := s.rip+5}

theorem opbe03000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rsi) (.imm 3), 5⟩ s = opbe03000000 s := by
  evaluateScalar opbe03000000
  all_goals try rfl

def opbaac050000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 1452}, rip := s.rip+5}

theorem opbaac050000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rdx) (.imm 1452), 5⟩ s = opbaac050000 s := by
  evaluateScalar opbaac050000
  all_goals try rfl

def ope81cfeffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-484)}

theorem ope81cfeffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-484)) = true) :
    step ⟨.call (.rel (-484)), 5⟩ s = ope81cfeffff s := by
  evaluateScalar ope81cfeffff
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opbe04000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 4}, rip := s.rip+5}

theorem opbe04000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rsi) (.imm 4), 5⟩ s = opbe04000000 s := by
  evaluateScalar opbe04000000
  all_goals try rfl

def op498b542468 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.r12+104)}, rip := s.rip+5}

theorem op498b542468_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 104}), 5⟩ s = op498b542468 s := by
  evaluateScalar op498b542468
  all_goals try rfl

def ope8cafdffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-566)}

theorem ope8cafdffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-566)) = true) :
    step ⟨.call (.rel (-566)), 5⟩ s = ope8cafdffff s := by
  evaluateScalar ope8cafdffff
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opbe05000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 5}, rip := s.rip+5}

theorem opbe05000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rsi) (.imm 5), 5⟩ s = opbe05000000 s := by
  evaluateScalar opbe05000000
  all_goals try rfl

def op498b542470 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.r12+112)}, rip := s.rip+5}

theorem op498b542470_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 112}), 5⟩ s = op498b542470 s := by
  evaluateScalar op498b542470
  all_goals try rfl

def ope878fdffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-648)}

theorem ope878fdffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-648)) = true) :
    step ⟨.call (.rel (-648)), 5⟩ s = ope878fdffff s := by
  evaluateScalar ope878fdffff
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opbe06000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 6}, rip := s.rip+5}

theorem opbe06000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rsi) (.imm 6), 5⟩ s = opbe06000000 s := by
  evaluateScalar opbe06000000
  all_goals try rfl

def ope826fdffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-730)}

theorem ope826fdffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-730)) = true) :
    step ⟨.call (.rel (-730)), 5⟩ s = ope826fdffff s := by
  evaluateScalar ope826fdffff
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opbe08000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 8}, rip := s.rip+5}

theorem opbe08000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rsi) (.imm 8), 5⟩ s = opbe08000000 s := by
  evaluateScalar opbe08000000
  all_goals try rfl

def op498b542478 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.r12+120)}, rip := s.rip+5}

theorem op498b542478_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 120}), 5⟩ s = op498b542478 s := by
  evaluateScalar op498b542478
  all_goals try rfl

def ope8d4fcffff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-812)}

theorem ope8d4fcffff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-812)) = true) :
    step ⟨.call (.rel (-812)), 5⟩ s = ope8d4fcffff s := by
  evaluateScalar ope8d4fcffff
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def opc6000c (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rax+0) 12, rip := s.rip+3}

theorem opc6000c_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rax}) (.imm 12), 3⟩ s = opc6000c s := by
  evaluateScalar opc6000c
  all_goals try rfl

def opc6400100 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rax+1) 0, rip := s.rip+4}

theorem opc6400100_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rax, disp := 1}) (.imm 0), 4⟩ s = opc6400100 s := by
  evaluateScalar opc6400100
  all_goals try rfl

def opc640020f (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rax+2) 15, rip := s.rip+4}

theorem opc640020f_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rax, disp := 2}) (.imm 15), 4⟩ s = opc640020f s := by
  evaluateScalar opc640020f
  all_goals try rfl

def opc6400308 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rax+3) 8, rip := s.rip+4}

theorem opc6400308_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rax, disp := 3}) (.imm 8), 4⟩ s = opc6400308 s := by
  evaluateScalar opc6400308
  all_goals try rfl

def op488d7804 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax + 4}, rip := s.rip+4}

theorem op488d7804_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rax, disp := 4}, 4⟩ s = op488d7804 s := by
  evaluateScalar op488d7804
  all_goals try rfl

def op488d7360 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx + 96}, rip := s.rip+4}

theorem op488d7360_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rbx, disp := 96}, 4⟩ s = op488d7360 s := by
  evaluateScalar op488d7360
  all_goals try rfl

def opba08000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 8}, rip := s.rip+5}

theorem opba08000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩ s = opba08000000 s := by
  evaluateScalar opba08000000
  all_goals try rfl

def op48837b1000 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) (Value.trunc .q 0) s.flags, rip := s.rip+5}

theorem op48837b1000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩ s = op48837b1000 s := by
  evaluateScalar op48837b1000
  all_goals try rfl

def op7420 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+32) else {s with rip := s.rip+2}

theorem op7420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .e 32, 2⟩ s = op7420 s := by
  evaluateScalar op7420
  all_goals try rfl

def opc60000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rax+0) 0, rip := s.rip+3}

theorem opc60000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rax}) (.imm 0), 3⟩ s = opc60000 s := by
  evaluateScalar opc60000
  all_goals try rfl

def op488b93e8000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rbx+232)}, rip := s.rip+7}

theorem op488b93e8000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 232}), 7⟩ s = op488b93e8000000 s := by
  evaluateScalar op488b93e8000000
  all_goals try rfl

def op885001 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rax+1) (Value.trunc .b s.regs.rdx), rip := s.rip+3}

theorem op885001_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .b (.mem {base := some .rax, disp := 1}) (.reg .rdx), 3⟩ s = op885001 s := by
  evaluateScalar op885001
  all_goals try rfl

def op488d7802 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax + 2}, rip := s.rip+4}

theorem op488d7802_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .rax, disp := 2}, 4⟩ s = op488d7802 s := by
  evaluateScalar op488d7802
  all_goals try rfl

def op488db3f0000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx + 240}, rip := s.rip+7}

theorem op488db3f0000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rbx, disp := 240}, 7⟩ s = op488db3f0000000 s := by
  evaluateScalar op488db3f0000000
  all_goals try rfl

def op4c29e8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r13}, flags := Flags.sub .q s.regs.rax s.regs.r13 s.flags, rip := s.rip+3}

theorem op4c29e8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (.reg .r13), 3⟩ s = op4c29e8 s := by
  evaluateScalar op4c29e8
  all_goals try rfl

def op4883e808 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-8}, flags := Flags.sub .q s.regs.rax 8 s.flags, rip := s.rip+4}

theorem op4883e808_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (.imm 8), 4⟩ s = op4883e808 s := by
  evaluateScalar op4883e808
  all_goals try rfl

def op49894500 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+0) s.regs.rax, rip := s.rip+4}

theorem op49894500_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩ s = op49894500 s := by
  evaluateScalar op49894500
  all_goals try rfl

def op31c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = op31c0 s := by
  evaluateScalar op31c0
  all_goals try rfl

def op4883c468 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+104}, flags := Flags.add .q s.regs.rsp 104 s.flags, rip := s.rip+4}

theorem op4883c468_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩ s = op4883c468 s := by
  evaluateScalar op4883c468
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

end Quic.TPWrite.X86_64
