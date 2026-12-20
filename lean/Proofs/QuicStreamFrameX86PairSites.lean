import Proofs.QuicStreamFramePair
import Proofs.QuicStreamFrameX86Fields

namespace Quic.StreamFrame.X86_64

open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

def inst385 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .b s.regs.rax (s.mem.readSize .b (s.regs.rsp+48))},rip := s.rip+4}

theorem at_inst385 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 385) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.reg .rax) (.mem {base := some .rsp, disp := 48}), 4⟩] s (inst385 s) := by
  apply wrapperAt e.geometry (size os _) 385 ⟨.mov .b (.reg .rax) (.mem {base := some .rsp, disp := 48}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst385
  all_goals try rfl

def inst389 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rdi) (Value.trunc .b s.regs.rax),rip := s.rip+2}

theorem at_inst389 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 389) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩] s (inst389 s) := by
  apply wrapperAt e.geometry (size os _) 389 ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst389
  all_goals try rfl

def inst391 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .b s.regs.rax (s.mem.readSize .b (s.regs.rsp+49))},rip := s.rip+4}

theorem at_inst391 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 391) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.reg .rax) (.mem {base := some .rsp, disp := 49}), 4⟩] s (inst391 s) := by
  apply wrapperAt e.geometry (size os _) 391 ⟨.mov .b (.reg .rax) (.mem {base := some .rsp, disp := 49}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst391
  all_goals try rfl

def inst395 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rdi+1) (Value.trunc .b s.regs.rax),rip := s.rip+3}

theorem at_inst395 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 395) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rdi, disp := 1}) (.reg .rax), 3⟩] s (inst395 s) := by
  apply wrapperAt e.geometry (size os _) 395 ⟨.mov .b (.mem {base := some .rdi, disp := 1}) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst395
  all_goals try rfl

end Quic.StreamFrame.X86_64
