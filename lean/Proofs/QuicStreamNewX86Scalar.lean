import Proofs.QuicStreamNewX86Decode

namespace Quic.StreamNew.X86_64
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

def op4883ec38 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-56}, flags := Flags.sub .q s.regs.rsp 56 s.flags, rip := s.rip+4}

theorem op4883ec38_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ s = op4883ec38 s := by
  evaluateScalar op4883ec38
  all_goals try rfl

def op4989ff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r15 := s.regs.rdi}, rip := s.rip+3}

theorem op4989ff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ s = op4989ff s := by
  evaluateScalar op4989ff
  all_goals try rfl

def op4889f5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rsi}, rip := s.rip+3}

theorem op4889f5_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ s = op4889f5 s := by
  evaluateScalar op4889f5
  all_goals try rfl

def op488b1e (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.mem.readSize .q (s.regs.rsi+0)}, rip := s.rip+3}

theorem op488b1e_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩ s = op488b1e s := by
  evaluateScalar op488b1e
  all_goals try rfl

def op4903bfa0030000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+(s.mem.readSize .q (s.regs.r15+928))}, flags := Flags.add .q s.regs.rdi (s.mem.readSize .q (s.regs.r15+928)) s.flags, rip := s.rip+7}

theorem op4903bfa0030000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rdi) (.mem {base := some .r15, disp := 928}), 7⟩ s = op4903bfa0030000 s := by
  evaluateScalar op4903bfa0030000
  all_goals try rfl

def op4989fd (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rdi}, rip := s.rip+3}

theorem op4989fd_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .r13) (.reg .rdi), 3⟩ s = op4989fd s := by
  evaluateScalar op4989fd
  all_goals try rfl

def op498db7a8030000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r15 + 936}, rip := s.rip+7}

theorem op498db7a8030000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .r15, disp := 936}, 7⟩ s = op498db7a8030000 s := by
  evaluateScalar op498db7a8030000
  all_goals try rfl

def op48c744242060010000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) 352, rip := s.rip+9}

theorem op48c744242060010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 352), 9⟩ s = op48c744242060010000 s := by
  evaluateScalar op48c744242060010000
  all_goals try rfl

def op488d542420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp + 32}, rip := s.rip+5}

theorem op488d542420_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ s = op488d542420 s := by
  evaluateScalar op488d542420
  all_goals try rfl

def op488d4c2428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp + 40}, rip := s.rip+5}

theorem op488d4c2428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ s = op488d4c2428 s := by
  evaluateScalar op488d4c2428
  all_goals try rfl

def ope8004effff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-45568)}

theorem ope8004effff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-45568)) = true) :
    step ⟨.call (.rel (-45568)), 5⟩ s = ope8004effff s := by
  evaluateScalar ope8004effff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op85c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags, rip := s.rip+2}

theorem op85c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ s = op85c0 s := by
  evaluateScalar op85c0
  all_goals try rfl

def op0f85b7000000 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+183) else {s with rip := s.rip+6}

theorem op0f85b7000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.jcc .ne 183, 6⟩ s = op0f85b7000000 s := by
  evaluateScalar op0f85b7000000
  all_goals try rfl

def op4c01fb (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rbx+s.regs.r15}, flags := Flags.add .q s.regs.rbx s.regs.r15 s.flags, rip := s.rip+3}

theorem op4c01fb_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩ s = op4c01fb s := by
  evaluateScalar op4c01fb
  all_goals try rfl

def op4c036c2428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.r13+(s.mem.readSize .q (s.regs.rsp+40))}, flags := Flags.add .q s.regs.r13 (s.mem.readSize .q (s.regs.rsp+40)) s.flags, rip := s.rip+5}

theorem op4c036c2428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩ s = op4c036c2428 s := by
  evaluateScalar op4c036c2428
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

def op498dbf90030000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15 + 912}, rip := s.rip+7}

theorem op498dbf90030000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .r15, disp := 912}, 7⟩ s = op498dbf90030000 s := by
  evaluateScalar op498dbf90030000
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

def ope8df4effff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-45345)}

theorem ope8df4effff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-45345)) = true) :
    step ⟨.call (.rel (-45345)), 5⟩ s = ope8df4effff s := by
  evaluateScalar ope8df4effff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op488b442428 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5}

theorem op488b442428_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ s = op488b442428 s := by
  evaluateScalar op488b442428
  all_goals try rfl

def op49894508 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+8) s.regs.rax, rip := s.rip+4}

theorem op49894508_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13, disp := 8}) (.reg .rax), 4⟩ s = op49894508 s := by
  evaluateScalar op49894508
  all_goals try rfl

def op8b03 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .d (s.mem.readSize .d s.regs.rbx)}, rip := s.rip+2}

theorem op8b03_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.mem {base := some .rbx}), 2⟩ s = op8b03 s := by
  evaluateScalar op8b03
  all_goals try rfl

def op49894510 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+16) s.regs.rax, rip := s.rip+4}

theorem op49894510_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13, disp := 16}) (.reg .rax), 4⟩ s = op49894510 s := by
  evaluateScalar op49894510
  all_goals try rfl

def op488b5508 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rbp+8)}, rip := s.rip+4}

theorem op488b5508_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 8}), 4⟩ s = op488b5508 s := by
  evaluateScalar op488b5508
  all_goals try rfl

def op49895520 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+32) s.regs.rdx, rip := s.rip+4}

theorem op49895520_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13, disp := 32}) (.reg .rdx), 4⟩ s = op49895520 s := by
  evaluateScalar op49895520
  all_goals try rfl

def op488b4510 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+16)}, rip := s.rip+4}

theorem op488b4510_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 16}), 4⟩ s = op488b4510 s := by
  evaluateScalar op488b4510
  all_goals try rfl

def op49894528 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+40) s.regs.rax, rip := s.rip+4}

theorem op49894528_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13, disp := 40}) (.reg .rax), 4⟩ s = op49894528 s := by
  evaluateScalar op49894528
  all_goals try rfl

def op31c0 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem op31c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = op31c0 s := by
  evaluateScalar op31c0
  all_goals try rfl

def op4883faff (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx (-1) s.flags, rip := s.rip+4}

theorem op4883faff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩ s = op4883faff s := by
  evaluateScalar op4883faff
  all_goals try rfl

def op0f94c0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .b s.regs.rax (if Cc.e.eval s.flags then 1 else 0)}, rip := s.rip+3}

theorem op0f94c0_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.setcc .e (.reg .rax), 3⟩ s = op0f94c0 s := by
  evaluateScalar op0f94c0
  all_goals try rfl

def op488b8cc310080000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbx+s.regs.rax*8+2064)}, rip := s.rip+8}

theorem op488b8cc310080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, index := some .rax, scale := .s8, disp := 2064}), 8⟩ s = op488b8cc310080000 s := by
  evaluateScalar op488b8cc310080000
  all_goals try rfl

def op49894d78 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+120) s.regs.rcx, rip := s.rip+4}

theorem op49894d78_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13, disp := 120}) (.reg .rcx), 4⟩ s = op49894d78 s := by
  evaluateScalar op49894d78
  all_goals try rfl

def op83c802 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := Value.trunc .d ((Value.trunc .d s.regs.rax) ||| 2#64)}, flags := Flags.logic .d (Value.trunc .d ((Value.trunc .d s.regs.rax) ||| 2#64)) s.undefBit.1 s.flags,rip := s.rip+3}

theorem op83c802_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .or .d (.reg .rax) (.imm 2), 3⟩ s = op83c802 s := by
  evaluateScalar op83c802
  all_goals try rfl

def op49894530 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+48) s.regs.rax, rip := s.rip+4}

theorem op49894530_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13, disp := 48}) (.reg .rax), 4⟩ s = op49894530 s := by
  evaluateScalar op49894530
  all_goals try rfl

def op49c78548010000ffffffff (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+328) (-1), rip := s.rip+11}

theorem op49c78548010000ffffffff_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13, disp := 328}) (.imm (-1)), 11⟩ s = op49c78548010000ffffffff s := by
  evaluateScalar op49c78548010000ffffffff
  all_goals try rfl

def op498b8780000000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+128)}, rip := s.rip+7}

theorem op498b8780000000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 128}), 7⟩ s = op498b8780000000 s := by
  evaluateScalar op498b8780000000
  all_goals try rfl

def op49898550010000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+336) s.regs.rax, rip := s.rip+7}

theorem op49898550010000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13, disp := 336}) (.reg .rax), 7⟩ s = op49898550010000 s := by
  evaluateScalar op49898550010000
  all_goals try rfl

def op488b8388080000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+2184)}, rip := s.rip+7}

theorem op488b8388080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2184}), 7⟩ s = op488b8388080000 s := by
  evaluateScalar op488b8388080000
  all_goals try rfl

def op49894518 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r13+24) s.regs.rax, rip := s.rip+4}

theorem op49894518_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13, disp := 24}) (.reg .rax), 4⟩ s = op49894518 s := by
  evaluateScalar op49894518
  all_goals try rfl

def op4c89e8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13}, rip := s.rip+3}

theorem op4c89e8_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩ s = op4c89e8 s := by
  evaluateScalar op4c89e8
  all_goals try rfl

def op498dbfa0030000 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15 + 928}, rip := s.rip+7}

theorem op498dbfa0030000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩ s = op498dbfa0030000 s := by
  evaluateScalar op498dbfa0030000
  all_goals try rfl

def ope8bf4effff (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-45377)}

theorem ope8bf4effff_eq (s : Cpu)
    (h0 : s.ms = none)
    (h1 : canonical (s.rip+5+(-45377)) = true) :
    step ⟨.call (.rel (-45377)), 5⟩ s = ope8bf4effff s := by
  evaluateScalar ope8bf4effff
  all_goals try rfl
  all_goals intro bad; exact False.elim (Bool.noConfusion (h1.symm.trans bad))

def op48898388080000 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+2184) s.regs.rax, rip := s.rip+7}

theorem op48898388080000_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rbx, disp := 2184}) (.reg .rax), 7⟩ s = op48898388080000 s := by
  evaluateScalar op48898388080000
  all_goals try rfl

def op4883c438 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+56}, flags := Flags.add .q s.regs.rsp 56 s.flags, rip := s.rip+4}

theorem op4883c438_eq (s : Cpu)
    (h0 : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ s = op4883c438 s := by
  evaluateScalar op4883c438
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

end Quic.StreamNew.X86_64
