import Proofs.QuicAppFramesBranch
import Proofs.QuicAppFramesX86Prologue

namespace Quic.AppFrames.X86_64

open X86
open Quic.Baseline Quic.AppFrames.Registered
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

def inst114 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2567)}

theorem at_inst114 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 114)
    (dest : canonical (a.b.entry+(-2448)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst114 s) := by
  have canon : canonical (s.rip+5+(-2567)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-2567))),5⟩ s = inst114 s := by
    clear pc
    evaluateScalar inst114
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 114 ⟨.call (.rel ((-2567))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst168 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2429)}

theorem at_inst168 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 168)
    (dest : canonical (a.b.entry+(-2256)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst168 s) := by
  have canon : canonical (s.rip+5+(-2429)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-2429))),5⟩ s = inst168 s := by
    clear pc
    evaluateScalar inst168
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 168 ⟨.call (.rel ((-2429))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst177 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2454)}

theorem at_inst177 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 177)
    (dest : canonical (a.b.entry+(-2272)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst177 s) := by
  have canon : canonical (s.rip+5+(-2454)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-2454))),5⟩ s = inst177 s := by
    clear pc
    evaluateScalar inst177
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 177 ⟨.call (.rel ((-2454))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst235 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2688)}

theorem at_inst235 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 235)
    (dest : canonical (a.b.entry+(-2448)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst235 s) := by
  have canon : canonical (s.rip+5+(-2688)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-2688))),5⟩ s = inst235 s := by
    clear pc
    evaluateScalar inst235
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 235 ⟨.call (.rel ((-2688))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst283 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2560)}

theorem at_inst283 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 283)
    (dest : canonical (a.b.entry+(-2272)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst283 s) := by
  have canon : canonical (s.rip+5+(-2560)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-2560))),5⟩ s = inst283 s := by
    clear pc
    evaluateScalar inst283
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 283 ⟨.call (.rel ((-2560))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst357 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2810)}

theorem at_inst357 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 357)
    (dest : canonical (a.b.entry+(-2448)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst357 s) := by
  have canon : canonical (s.rip+5+(-2810)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-2810))),5⟩ s = inst357 s := by
    clear pc
    evaluateScalar inst357
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 357 ⟨.call (.rel ((-2810))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst404 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-66953)}

theorem at_inst404 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 404)
    (dest : canonical (a.b.entry+(-66544)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst404 s) := by
  have canon : canonical (s.rip+5+(-66953)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-66953))),5⟩ s = inst404 s := by
    clear pc
    evaluateScalar inst404
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 404 ⟨.call (.rel ((-66953))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst471 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2732)}

theorem at_inst471 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 471)
    (dest : canonical (a.b.entry+(-2256)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst471 s) := by
  have canon : canonical (s.rip+5+(-2732)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-2732))),5⟩ s = inst471 s := by
    clear pc
    evaluateScalar inst471
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 471 ⟨.call (.rel ((-2732))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst480 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2757)}

theorem at_inst480 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 480)
    (dest : canonical (a.b.entry+(-2272)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst480 s) := by
  have canon : canonical (s.rip+5+(-2757)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-2757))),5⟩ s = inst480 s := by
    clear pc
    evaluateScalar inst480
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 480 ⟨.call (.rel ((-2757))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst546 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2999)}

theorem at_inst546 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 546)
    (dest : canonical (a.b.entry+(-2448)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst546 s) := by
  have canon : canonical (s.rip+5+(-2999)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-2999))),5⟩ s = inst546 s := by
    clear pc
    evaluateScalar inst546
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 546 ⟨.call (.rel ((-2999))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst593 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-67142)}

theorem at_inst593 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 593)
    (dest : canonical (a.b.entry+(-66544)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst593 s) := by
  have canon : canonical (s.rip+5+(-67142)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-67142))),5⟩ s = inst593 s := by
    clear pc
    evaluateScalar inst593
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 593 ⟨.call (.rel ((-67142))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst656 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2917)}

theorem at_inst656 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 656)
    (dest : canonical (a.b.entry+(-2256)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst656 s) := by
  have canon : canonical (s.rip+5+(-2917)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-2917))),5⟩ s = inst656 s := by
    clear pc
    evaluateScalar inst656
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 656 ⟨.call (.rel ((-2917))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst665 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-2942)}

theorem at_inst665 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 665)
    (dest : canonical (a.b.entry+(-2272)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst665 s) := by
  have canon : canonical (s.rip+5+(-2942)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-2942))),5⟩ s = inst665 s := by
    clear pc
    evaluateScalar inst665
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 665 ⟨.call (.rel ((-2942))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst731 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-3184)}

theorem at_inst731 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 731)
    (dest : canonical (a.b.entry+(-2448)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst731 s) := by
  have canon : canonical (s.rip+5+(-3184)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-3184))),5⟩ s = inst731 s := by
    clear pc
    evaluateScalar inst731
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 731 ⟨.call (.rel ((-3184))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst778 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-67327)}

theorem at_inst778 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 778)
    (dest : canonical (a.b.entry+(-66544)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst778 s) := by
  have canon : canonical (s.rip+5+(-67327)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-67327))),5⟩ s = inst778 s := by
    clear pc
    evaluateScalar inst778
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 778 ⟨.call (.rel ((-67327))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst841 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-3102)}

theorem at_inst841 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 841)
    (dest : canonical (a.b.entry+(-2256)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst841 s) := by
  have canon : canonical (s.rip+5+(-3102)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-3102))),5⟩ s = inst841 s := by
    clear pc
    evaluateScalar inst841
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 841 ⟨.call (.rel ((-3102))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst850 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-3127)}

theorem at_inst850 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 850)
    (dest : canonical (a.b.entry+(-2272)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst850 s) := by
  have canon : canonical (s.rip+5+(-3127)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-3127))),5⟩ s = inst850 s := by
    clear pc
    evaluateScalar inst850
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 850 ⟨.call (.rel ((-3127))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst904 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(-67581)}

theorem at_inst904 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 904)
    (dest : canonical (a.b.entry+(-66672)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst904 s) := by
  have canon : canonical (s.rip+5+(-67581)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((-67581))),5⟩ s = inst904 s := by
    clear pc
    evaluateScalar inst904
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 904 ⟨.call (.rel ((-67581))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

def inst1008 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(123)}

theorem at_inst1008 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 1008)
    (dest : canonical (a.b.entry+(1136)) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst1008 s) := by
  have canon : canonical (s.rip+5+(123)) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel ((123))),5⟩ s = inst1008 s := by
    clear pc
    evaluateScalar inst1008
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 1008 ⟨.call (.rel ((123))),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

end Quic.AppFrames.X86_64
