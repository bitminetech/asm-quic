import Proofs.QuicOnClientHelloX86SuiteRead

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

def inst499 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 4865 s.flags,rip := s.rip+7}

theorem at_inst499 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 499) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 4865), 7⟩] s (inst499 s) := by
  apply wrapperAt e.geometry (size os _) 499 ⟨.bin .cmp .q (.reg .rdx) (.imm 4865), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst499
  all_goals try rfl

def inst506 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+(-134)) else {s with rip := s.rip+6}

theorem at_inst506 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 506) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne (-134), 6⟩] s (inst506 s) := by
  apply wrapperAt e.geometry (size os _) 506 ⟨.jcc .ne (-134), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst506
  all_goals try rfl

def inst512 (s : Cpu) : Cpu :=
  let v := s.mem.readSize .q s.regs.rsp ||| 2
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.rsp v,flags := Flags.logic .q v s.undefBit.1 s.flags,rip := s.rip+5}

theorem at_inst512 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 512) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 2), 5⟩] s (inst512 s) := by
  apply wrapperAt e.geometry (size os _) 512 ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 2), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst512
  all_goals try rfl

def inst517 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-144))

theorem at_inst517 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 517) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-144)), 5⟩] s (inst517 s) := by
  apply wrapperAt e.geometry (size os _) 517 ⟨.jmp (.rel (-144)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst517
  all_goals try rfl

end Quic.OnClientHello.X86_64
