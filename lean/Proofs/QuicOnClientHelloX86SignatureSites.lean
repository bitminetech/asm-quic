import Proofs.QuicOnClientHelloX86CertifySignature

namespace Quic.OnClientHello.X86_64

open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

def inst2156 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+8024},rip := s.rip+7}

theorem at_inst2156 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2156) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 8024}, 7⟩] s (inst2156 s) := by
  apply wrapperAt e.geometry (size os _) 2156 ⟨.lea .q .rdi {base := some .r14, disp := 8024}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2156
  all_goals try rfl

def inst2163 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst2163 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2163) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst2163 s) := by
  apply wrapperAt e.geometry (size os _) 2163 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2163
  all_goals try rfl

def inst2168 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+40},rip := s.rip+5}

theorem at_inst2168 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2168) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (inst2168 s) := by
  apply wrapperAt e.geometry (size os _) 2168 ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2168
  all_goals try rfl

def inst2173 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+18446744073709546654}

theorem at_inst2173 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 2173)
    (dest : canonical (a.b.entry-2784) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst2173 s) := by
  have canon : canonical (s.rip+5+18446744073709546654) = true := by
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    rw [BitVec.sub_eq_add_neg] at dest
    exact dest
  have stepEq : step ⟨.call (.rel (18446744073709546654)),5⟩ s = inst2173 s := by
    clear pc
    evaluateScalar inst2173
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 2173 ⟨.call (.rel (18446744073709546654)),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

end Quic.OnClientHello.X86_64
