import Proofs.QuicFramesOutX86Admission

namespace Quic.FramesOut.X86_64

open X86
open Quic.Baseline Quic.FramesOut.Registered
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

def inst608 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r14+384)},rip := s.rip+7}

theorem at_inst608 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 608) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r14, disp := 384}), 7⟩] s (inst608 s) := by
  apply wrapperAt e.geometry (size os _) 608 ⟨.mov .q (.reg .rcx) (.mem {base := some .r14, disp := 384}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst608
  all_goals try rfl

def inst615 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.r14+376)) s.flags,rip := s.rip+7}

theorem at_inst615 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 615) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .r14, disp := 376}), 7⟩] s (inst615 s) := by
  apply wrapperAt e.geometry (size os _) 615 ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .r14, disp := 376}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst615
  all_goals try rfl

def inst622 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+401) else {s with rip := s.rip+6}

theorem at_inst622 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 622) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 401, 6⟩] s (inst622 s) := by
  apply wrapperAt e.geometry (size os _) 622 ⟨.jcc .ae 401, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst622
  all_goals try rfl

end Quic.FramesOut.X86_64
