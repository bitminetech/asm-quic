import Proofs.QuicOnClientHelloX86CertifyProtocol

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

def inst2238 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+8024},rip := s.rip+7}

theorem at_inst2238 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2238) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 8024}, 7⟩] s (inst2238 s) := by
  apply wrapperAt e.geometry (size os _) 2238 ⟨.lea .q .rdi {base := some .r14, disp := 8024}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2238
  all_goals try rfl

def inst2245 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst2245 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2245) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst2245 s) := by
  apply wrapperAt e.geometry (size os _) 2245 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2245
  all_goals try rfl

def inst2250 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+40},rip := s.rip+5}

theorem at_inst2250 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2250) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (inst2250 s) := by
  apply wrapperAt e.geometry (size os _) 2250 ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2250
  all_goals try rfl

def inst2255 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+18446744073709546428}

theorem at_inst2255 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 2255)
    (dest : canonical (a.b.entry-2928) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (inst2255 s) := by
  have canon : canonical (s.rip+5+18446744073709546428) = true := by
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]
    rw [BitVec.sub_eq_add_neg] at dest
    exact dest
  have stepEq : step ⟨.call (.rel (18446744073709546428)),5⟩ s = inst2255 s := by
    clear pc
    evaluateScalar inst2255
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) 2255 ⟨.call (.rel (18446744073709546428)),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

end Quic.OnClientHello.X86_64
