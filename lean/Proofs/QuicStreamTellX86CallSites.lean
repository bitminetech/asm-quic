import Proofs.QuicStreamTellBranch
import Proofs.QuicStreamTellX86Prologue

namespace Quic.StreamTell.X86_64

open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}

def inst86 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50059)}

theorem at_inst86 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 86)
    (dest : canonical (a.b.entry+(-49968)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst86 s) := by
  have canon : canonical (s.rip+5+(-50059)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-50059))),5⟩ s = inst86 s := by
    clear pc
    evaluateScalar inst86
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 86 ⟨.call (.rel ((-50059))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst139 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50208)}

theorem at_inst139 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 139)
    (dest : canonical (a.b.entry+(-50064)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst139 s) := by
  have canon : canonical (s.rip+5+(-50208)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-50208))),5⟩ s = inst139 s := by
    clear pc
    evaluateScalar inst139
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 139 ⟨.call (.rel ((-50208))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst175 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-49652)}

theorem at_inst175 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 175)
    (dest : canonical (a.b.entry+(-49472)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst175 s) := by
  have canon : canonical (s.rip+5+(-49652)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-49652))),5⟩ s = inst175 s := by
    clear pc
    evaluateScalar inst175
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 175 ⟨.call (.rel ((-49652))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst191 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-49764)}

theorem at_inst191 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 191)
    (dest : canonical (a.b.entry+(-49568)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst191 s) := by
  have canon : canonical (s.rip+5+(-49764)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-49764))),5⟩ s = inst191 s := by
    clear pc
    evaluateScalar inst191
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 191 ⟨.call (.rel ((-49764))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst270 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50243)}

theorem at_inst270 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 270)
    (dest : canonical (a.b.entry+(-49968)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst270 s) := by
  have canon : canonical (s.rip+5+(-50243)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-50243))),5⟩ s = inst270 s := by
    clear pc
    evaluateScalar inst270
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 270 ⟨.call (.rel ((-50243))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst351 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50420)}

theorem at_inst351 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 351)
    (dest : canonical (a.b.entry+(-50064)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst351 s) := by
  have canon : canonical (s.rip+5+(-50420)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-50420))),5⟩ s = inst351 s := by
    clear pc
    evaluateScalar inst351
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 351 ⟨.call (.rel ((-50420))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst388 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-49865)}

theorem at_inst388 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 388)
    (dest : canonical (a.b.entry+(-49472)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst388 s) := by
  have canon : canonical (s.rip+5+(-49865)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-49865))),5⟩ s = inst388 s := by
    clear pc
    evaluateScalar inst388
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 388 ⟨.call (.rel ((-49865))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst420 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-51529)}

theorem at_inst420 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 420)
    (dest : canonical (a.b.entry+(-51104)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst420 s) := by
  have canon : canonical (s.rip+5+(-51529)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-51529))),5⟩ s = inst420 s := by
    clear pc
    evaluateScalar inst420
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 420 ⟨.call (.rel ((-51529))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst480 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-51237)}

theorem at_inst480 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 480)
    (dest : canonical (a.b.entry+(-50752)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst480 s) := by
  have canon : canonical (s.rip+5+(-51237)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-51237))),5⟩ s = inst480 s := by
    clear pc
    evaluateScalar inst480
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 480 ⟨.call (.rel ((-51237))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst570 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50543)}

theorem at_inst570 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 570)
    (dest : canonical (a.b.entry+(-49968)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst570 s) := by
  have canon : canonical (s.rip+5+(-50543)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-50543))),5⟩ s = inst570 s := by
    clear pc
    evaluateScalar inst570
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 570 ⟨.call (.rel ((-50543))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst623 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50692)}

theorem at_inst623 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 623)
    (dest : canonical (a.b.entry+(-50064)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst623 s) := by
  have canon : canonical (s.rip+5+(-50692)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-50692))),5⟩ s = inst623 s := by
    clear pc
    evaluateScalar inst623
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 623 ⟨.call (.rel ((-50692))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst659 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50136)}

theorem at_inst659 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 659)
    (dest : canonical (a.b.entry+(-49472)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst659 s) := by
  have canon : canonical (s.rip+5+(-50136)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-50136))),5⟩ s = inst659 s := by
    clear pc
    evaluateScalar inst659
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 659 ⟨.call (.rel ((-50136))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst695 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50668)}

theorem at_inst695 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 695)
    (dest : canonical (a.b.entry+(-49968)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst695 s) := by
  have canon : canonical (s.rip+5+(-50668)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-50668))),5⟩ s = inst695 s := by
    clear pc
    evaluateScalar inst695
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 695 ⟨.call (.rel ((-50668))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst748 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50817)}

theorem at_inst748 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 748)
    (dest : canonical (a.b.entry+(-50064)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst748 s) := by
  have canon : canonical (s.rip+5+(-50817)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-50817))),5⟩ s = inst748 s := by
    clear pc
    evaluateScalar inst748
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 748 ⟨.call (.rel ((-50817))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst784 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50261)}

theorem at_inst784 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 784)
    (dest : canonical (a.b.entry+(-49472)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst784 s) := by
  have canon : canonical (s.rip+5+(-50261)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-50261))),5⟩ s = inst784 s := by
    clear pc
    evaluateScalar inst784
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 784 ⟨.call (.rel ((-50261))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst846 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50819)}

theorem at_inst846 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 846)
    (dest : canonical (a.b.entry+(-49968)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst846 s) := by
  have canon : canonical (s.rip+5+(-50819)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-50819))),5⟩ s = inst846 s := by
    clear pc
    evaluateScalar inst846
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 846 ⟨.call (.rel ((-50819))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst899 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50968)}

theorem at_inst899 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 899)
    (dest : canonical (a.b.entry+(-50064)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst899 s) := by
  have canon : canonical (s.rip+5+(-50968)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-50968))),5⟩ s = inst899 s := by
    clear pc
    evaluateScalar inst899
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 899 ⟨.call (.rel ((-50968))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst935 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-50412)}

theorem at_inst935 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 935)
    (dest : canonical (a.b.entry+(-49472)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst935 s) := by
  have canon : canonical (s.rip+5+(-50412)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-50412))),5⟩ s = inst935 s := by
    clear pc
    evaluateScalar inst935
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 935 ⟨.call (.rel ((-50412))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst976 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(171)}

theorem at_inst976 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 976)
    (dest : canonical (a.b.entry+(1152)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst976 s) := by
  have canon : canonical (s.rip+5+(171)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((171))),5⟩ s = inst976 s := by
    clear pc
    evaluateScalar inst976
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 976 ⟨.call (.rel ((171))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst1113 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-4990)}

theorem at_inst1113 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 1113)
    (dest : canonical (a.b.entry+(-3872)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst1113 s) := by
  have canon : canonical (s.rip+5+(-4990)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-4990))),5⟩ s = inst1113 s := by
    clear pc
    evaluateScalar inst1113
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 1113 ⟨.call (.rel ((-4990))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

end Quic.StreamTell.X86_64
