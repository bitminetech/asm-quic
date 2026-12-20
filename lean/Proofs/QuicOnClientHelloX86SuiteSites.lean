import Proofs.QuicOnClientHelloX86SuiteLength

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

def inst360 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rax+s.regs.rdx},rip := s.rip+4}

theorem at_inst360 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 360) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r12 {base := some .rax, index := some .rdx}, 4⟩] s (inst360 s) := by
  apply wrapperAt e.geometry (size os _) 360 ⟨.lea .q .r12 {base := some .rax, index := some .rdx}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst360
  all_goals try rfl

def inst364 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 s.regs.r13 s.flags,rip := s.rip+3}

theorem at_inst364 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 364) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩] s (inst364 s) := by
  apply wrapperAt e.geometry (size os _) 364 ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst364
  all_goals try rfl

def inst367 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+2091) else {s with rip := s.rip+6}

theorem at_inst367 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 367) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 2091, 6⟩] s (inst367 s) := by
  apply wrapperAt e.geometry (size os _) 367 ⟨.jcc .a 2091, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst367
  all_goals try rfl

def inst373 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.r12,rip := s.rip+5}

theorem at_inst373 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 373) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r12), 5⟩] s (inst373 s) := by
  apply wrapperAt e.geometry (size os _) 373 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r12), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst373
  all_goals try rfl

end Quic.OnClientHello.X86_64
