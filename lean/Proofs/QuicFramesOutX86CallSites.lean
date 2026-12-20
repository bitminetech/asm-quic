import Proofs.QuicFramesOutBranch
import Proofs.QuicFramesOutX86Prologue

namespace Quic.FramesOut.X86_64

open X86
open Quic.Baseline Quic.FramesOut.Registered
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

def inst166 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(1749)}

theorem at_inst166 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 166)
    (dest : canonical (a.b.entry+(1920)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst166 s) := by
  have canon : canonical (s.rip+5+(1749)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((1749))),5⟩ s = inst166 s := by
    clear pc
    evaluateScalar inst166
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 166 ⟨.call (.rel ((1749))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst231 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(1044)}

theorem at_inst231 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 231)
    (dest : canonical (a.b.entry+(1280)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst231 s) := by
  have canon : canonical (s.rip+5+(1044)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((1044))),5⟩ s = inst231 s := by
    clear pc
    evaluateScalar inst231
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 231 ⟨.call (.rel ((1044))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst398 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-64739)}

theorem at_inst398 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 398)
    (dest : canonical (a.b.entry+(-64336)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst398 s) := by
  have canon : canonical (s.rip+5+(-64739)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-64739))),5⟩ s = inst398 s := by
    clear pc
    evaluateScalar inst398
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 398 ⟨.call (.rel ((-64739))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst496 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-26629)}

theorem at_inst496 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 496)
    (dest : canonical (a.b.entry+(-26128)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst496 s) := by
  have canon : canonical (s.rip+5+(-26629)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-26629))),5⟩ s = inst496 s := by
    clear pc
    evaluateScalar inst496
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 496 ⟨.call (.rel ((-26629))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst561 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-26694)}

theorem at_inst561 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 561)
    (dest : canonical (a.b.entry+(-26128)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst561 s) := by
  have canon : canonical (s.rip+5+(-26694)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-26694))),5⟩ s = inst561 s := by
    clear pc
    evaluateScalar inst561
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 561 ⟨.call (.rel ((-26694))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst661 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-906)}

theorem at_inst661 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 661)
    (dest : canonical (a.b.entry+(-240)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst661 s) := by
  have canon : canonical (s.rip+5+(-906)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-906))),5⟩ s = inst661 s := by
    clear pc
    evaluateScalar inst661
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 661 ⟨.call (.rel ((-906))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst783 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-65124)}

theorem at_inst783 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 783)
    (dest : canonical (a.b.entry+(-64336)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst783 s) := by
  have canon : canonical (s.rip+5+(-65124)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-65124))),5⟩ s = inst783 s := by
    clear pc
    evaluateScalar inst783
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 783 ⟨.call (.rel ((-65124))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst840 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-65069)}

theorem at_inst840 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 840)
    (dest : canonical (a.b.entry+(-64224)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst840 s) := by
  have canon : canonical (s.rip+5+(-65069)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-65069))),5⟩ s = inst840 s := by
    clear pc
    evaluateScalar inst840
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 840 ⟨.call (.rel ((-65069))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst926 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-67187)}

theorem at_inst926 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 926)
    (dest : canonical (a.b.entry+(-66256)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst926 s) := by
  have canon : canonical (s.rip+5+(-67187)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-67187))),5⟩ s = inst926 s := by
    clear pc
    evaluateScalar inst926
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 926 ⟨.call (.rel ((-67187))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst1011 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-1064)}

theorem at_inst1011 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 1011)
    (dest : canonical (a.b.entry+(-48)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst1011 s) := by
  have canon : canonical (s.rip+5+(-1064)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-1064))),5⟩ s = inst1011 s := by
    clear pc
    evaluateScalar inst1011
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 1011 ⟨.call (.rel ((-1064))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst1024 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-1093)}

theorem at_inst1024 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 1024)
    (dest : canonical (a.b.entry+(-64)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst1024 s) := by
  have canon : canonical (s.rip+5+(-1093)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-1093))),5⟩ s = inst1024 s := by
    clear pc
    evaluateScalar inst1024
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 1024 ⟨.call (.rel ((-1093))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst1107 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(1096)}

theorem at_inst1107 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 1107)
    (dest : canonical (a.b.entry+(2208)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst1107 s) := by
  have canon : canonical (s.rip+5+(1096)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((1096))),5⟩ s = inst1107 s := by
    clear pc
    evaluateScalar inst1107
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 1107 ⟨.call (.rel ((1096))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst1194 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-1439)}

theorem at_inst1194 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 1194)
    (dest : canonical (a.b.entry+(-240)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst1194 s) := by
  have canon : canonical (s.rip+5+(-1439)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-1439))),5⟩ s = inst1194 s := by
    clear pc
    evaluateScalar inst1194
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 1194 ⟨.call (.rel ((-1439))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst1225 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-1294)}

theorem at_inst1225 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 1225)
    (dest : canonical (a.b.entry+(-64)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst1225 s) := by
  have canon : canonical (s.rip+5+(-1294)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-1294))),5⟩ s = inst1225 s := by
    clear pc
    evaluateScalar inst1225
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 1225 ⟨.call (.rel ((-1294))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

end Quic.FramesOut.X86_64
