import Proofs.QuicOnClientHelloX86CheckSignature
import Proofs.QuicOnClientHelloX86CheckALPN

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

def inst2192 (s : Cpu) : Cpu :=
  let v := s.mem.readSize .q s.regs.rsp ||| 4
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.rsp v,flags := Flags.logic .q v s.undefBit.1 s.flags,rip := s.rip+5}

theorem at_inst2192 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2192) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 4), 5⟩] s (inst2192 s) := by
  apply wrapperAt e.geometry (size os _) 2192 ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 4), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2192
  all_goals try rfl

def inst2197 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-1379))

theorem at_inst2197 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2197) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-1379)), 5⟩] s (inst2197 s) := by
  apply wrapperAt e.geometry (size os _) 2197 ⟨.jmp (.rel (-1379)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2197
  all_goals try rfl

def inst2272 (s : Cpu) : Cpu :=
  let v := s.mem.readSize .q s.regs.rsp ||| 8
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.rsp v,flags := Flags.logic .q v s.undefBit.1 s.flags,rip := s.rip+5}

theorem at_inst2272 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2272) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 8), 5⟩] s (inst2272 s) := by
  apply wrapperAt e.geometry (size os _) 2272 ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 8), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2272
  all_goals try rfl

def inst2277 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-1459))

theorem at_inst2277 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2277) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-1459)), 5⟩] s (inst2277 s) := by
  apply wrapperAt e.geometry (size os _) 2277 ⟨.jmp (.rel (-1459)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2277
  all_goals try rfl

end Quic.OnClientHello.X86_64
