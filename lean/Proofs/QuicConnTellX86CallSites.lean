import Proofs.QuicConnTellBranch
import Proofs.QuicConnTellX86Prologue

namespace Quic.ConnTell.X86_64

open X86
open Quic.Baseline Quic.ConnTell.Registered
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

def inst79 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-74260)}

theorem at_inst79 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 79)
    (dest : canonical (a.b.entry+(-74176)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst79 s) := by
  have canon : canonical (s.rip+5+(-74260)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-74260))),5⟩ s = inst79 s := by
    clear pc
    evaluateScalar inst79
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 79 ⟨.call (.rel ((-74260))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst134 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-74411)}

theorem at_inst134 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 134)
    (dest : canonical (a.b.entry+(-74272)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst134 s) := by
  have canon : canonical (s.rip+5+(-74411)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-74411))),5⟩ s = inst134 s := by
    clear pc
    evaluateScalar inst134
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 134 ⟨.call (.rel ((-74411))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst169 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-73950)}

theorem at_inst169 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 169)
    (dest : canonical (a.b.entry+(-73776)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst169 s) := by
  have canon : canonical (s.rip+5+(-73950)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-73950))),5⟩ s = inst169 s := by
    clear pc
    evaluateScalar inst169
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 169 ⟨.call (.rel ((-73950))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst225 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-75542)}

theorem at_inst225 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 225)
    (dest : canonical (a.b.entry+(-75312)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst225 s) := by
  have canon : canonical (s.rip+5+(-75542)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-75542))),5⟩ s = inst225 s := by
    clear pc
    evaluateScalar inst225
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 225 ⟨.call (.rel ((-75542))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst262 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-75579)}

theorem at_inst262 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 262)
    (dest : canonical (a.b.entry+(-75312)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst262 s) := by
  have canon : canonical (s.rip+5+(-75579)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-75579))),5⟩ s = inst262 s := by
    clear pc
    evaluateScalar inst262
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 262 ⟨.call (.rel ((-75579))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst338 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-73863)}

theorem at_inst338 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 338)
    (dest : canonical (a.b.entry+(-73520)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst338 s) := by
  have canon : canonical (s.rip+5+(-73863)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-73863))),5⟩ s = inst338 s := by
    clear pc
    evaluateScalar inst338
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 338 ⟨.call (.rel ((-73863))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst392 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-24605)}

theorem at_inst392 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 392)
    (dest : canonical (a.b.entry+(-24208)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst392 s) := by
  have canon : canonical (s.rip+5+(-24605)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-24605))),5⟩ s = inst392 s := by
    clear pc
    evaluateScalar inst392
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 392 ⟨.call (.rel ((-24605))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst456 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-74637)}

theorem at_inst456 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 456)
    (dest : canonical (a.b.entry+(-74176)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst456 s) := by
  have canon : canonical (s.rip+5+(-74637)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-74637))),5⟩ s = inst456 s := by
    clear pc
    evaluateScalar inst456
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 456 ⟨.call (.rel ((-74637))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst509 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-74786)}

theorem at_inst509 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 509)
    (dest : canonical (a.b.entry+(-74272)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst509 s) := by
  have canon : canonical (s.rip+5+(-74786)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-74786))),5⟩ s = inst509 s := by
    clear pc
    evaluateScalar inst509
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 509 ⟨.call (.rel ((-74786))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst555 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-74736)}

theorem at_inst555 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 555)
    (dest : canonical (a.b.entry+(-74176)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst555 s) := by
  have canon : canonical (s.rip+5+(-74736)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-74736))),5⟩ s = inst555 s := by
    clear pc
    evaluateScalar inst555
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 555 ⟨.call (.rel ((-74736))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst604 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-74881)}

theorem at_inst604 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 604)
    (dest : canonical (a.b.entry+(-74272)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst604 s) := by
  have canon : canonical (s.rip+5+(-74881)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-74881))),5⟩ s = inst604 s := by
    clear pc
    evaluateScalar inst604
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 604 ⟨.call (.rel ((-74881))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst635 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-74416)}

theorem at_inst635 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 635)
    (dest : canonical (a.b.entry+(-73776)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst635 s) := by
  have canon : canonical (s.rip+5+(-74416)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-74416))),5⟩ s = inst635 s := by
    clear pc
    evaluateScalar inst635
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 635 ⟨.call (.rel ((-74416))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

end Quic.ConnTell.X86_64
