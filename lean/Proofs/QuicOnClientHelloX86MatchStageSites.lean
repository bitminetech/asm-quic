import Proofs.QuicOnClientHelloScratchCopy
import Proofs.QuicOnClientHelloX86MatchSize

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

def inst2139 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rcx,rip := s.rip+5}

theorem at_inst2139 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2139) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩] s (inst2139 s) := by
  apply wrapperAt e.geometry (size os _) 2139 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2139
  all_goals try rfl

def inst2144 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rax},rip := s.rip+3}

theorem at_inst2144 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2144) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩] s (inst2144 s) := by
  apply wrapperAt e.geometry (size os _) 2144 ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2144
  all_goals try rfl

def inst2147 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+8024},rip := s.rip+7}

theorem at_inst2147 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2147) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 8024}, 7⟩] s (inst2147 s) := by
  apply wrapperAt e.geometry (size os _) 2147 ⟨.lea .q .rdi {base := some .r14, disp := 8024}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2147
  all_goals try rfl

def inst2221 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rcx,rip := s.rip+5}

theorem at_inst2221 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2221) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩] s (inst2221 s) := by
  apply wrapperAt e.geometry (size os _) 2221 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2221
  all_goals try rfl

def inst2226 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rax},rip := s.rip+3}

theorem at_inst2226 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2226) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩] s (inst2226 s) := by
  apply wrapperAt e.geometry (size os _) 2226 ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2226
  all_goals try rfl

def inst2229 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14+8024},rip := s.rip+7}

theorem at_inst2229 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2229) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r14, disp := 8024}, 7⟩] s (inst2229 s) := by
  apply wrapperAt e.geometry (size os _) 2229 ⟨.lea .q .rdi {base := some .r14, disp := 8024}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2229
  all_goals try rfl

end Quic.OnClientHello.X86_64
