import Proofs.QuicOnEEX86CertifyProtocol

namespace Quic.OnEE.X86_64

open X86
open Quic.Baseline Quic.OnEE.Registered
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

def inst435 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+8024},rip := s.rip+7}

theorem at_inst435 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 435) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 8024}, 7⟩] s (inst435 s) := by
  apply wrapperAt e.geometry (size os _) 435 ⟨.lea .q .rdi {base := some .r14, disp := 8024}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst435
  all_goals try rfl

def inst442 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst442 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 442) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst442 s) := by
  apply wrapperAt e.geometry (size os _) 442 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst442
  all_goals try rfl

def inst447 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+40},rip := s.rip+5}

theorem at_inst447 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 447) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (inst447 s) := by
  apply wrapperAt e.geometry (size os _) 447 ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst447
  all_goals try rfl

def inst452 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+135}

theorem at_inst452 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 452)
    (dest : canonical (a.b.entry+592) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst452 s) := by
  have canon : canonical (s.rip+5+135) = true := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];exact dest
  have stepEq : step ⟨.call (.rel (135)),5⟩ s = inst452 s := by
    clear pc
    evaluateScalar inst452
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 452 ⟨.call (.rel (135)),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

end Quic.OnEE.X86_64
