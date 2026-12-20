import Proofs.QuicFramesOutX86Boundary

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

def inst65 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+8)) 3 s.flags,rip := s.rip+5}

theorem at_inst65 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 65) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 3), 5⟩] s (inst65 s) := by
  apply wrapperAt e.geometry (size os _) 65 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 3), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst65
  all_goals try rfl

def inst70 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+207) else {s with rip := s.rip+6}

theorem at_inst70 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 70) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 207, 6⟩] s (inst70 s) := by
  apply wrapperAt e.geometry (size os _) 70 ⟨.jcc .e 207, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst70
  all_goals try rfl

def inst76 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r14+72)) 0 s.flags,rip := s.rip+5}

theorem at_inst76 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 76) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .r14, disp := 72}) (.imm 0), 5⟩] s (inst76 s) := by
  apply wrapperAt e.geometry (size os _) 76 ⟨.bin .cmp .q (.mem {base := some .r14, disp := 72}) (.imm 0), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst76
  all_goals try rfl

def inst81 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+521) else {s with rip := s.rip+6}

theorem at_inst81 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 81) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 521, 6⟩] s (inst81 s) := by
  apply wrapperAt e.geometry (size os _) 81 ⟨.jcc .e 521, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst81
  all_goals try rfl

end Quic.FramesOut.X86_64
