import Proofs.QuicOnClientHelloX86KeyRead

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

def inst2036 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rsp+72)},rip := s.rip+5}

theorem at_inst2036 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2036) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 72}), 5⟩] s (inst2036 s) := by
  apply wrapperAt e.geometry (size os _) 2036 ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 72}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2036
  all_goals try rfl

end Quic.OnClientHello.X86_64
