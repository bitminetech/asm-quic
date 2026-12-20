import Proofs.QuicStreamOutX86Attempt

namespace Quic.StreamOut.X86_64

open X86
open Quic.Baseline Quic.StreamOut.Registered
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

def inst1339 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12 - s.mem.readSize .q (s.regs.rsp+104)},flags := Flags.sub .q s.regs.r12 (s.mem.readSize .q (s.regs.rsp+104)) s.flags,rip := s.rip+5}

theorem at_inst1339 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1339) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .r12) (.mem {base := some .rsp, disp := 104}), 5⟩] s (inst1339 s) := by
  apply wrapperAt e.geometry (size os _) 1339 ⟨.bin .sub .q (.reg .r12) (.mem {base := some .rsp, disp := 104}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1339
  all_goals try rfl

def inst1344 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+96)},rip := s.rip+5}

theorem at_inst1344 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1344) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 96}), 5⟩] s (inst1344 s) := by
  apply wrapperAt e.geometry (size os _) 1344 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 96}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1344
  all_goals try rfl

def inst1349 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rdx s.regs.r12,rip := s.rip+3}

theorem at_inst1349 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1349) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rdx}) (.reg .r12), 3⟩] s (inst1349 s) := by
  apply wrapperAt e.geometry (size os _) 1349 ⟨.mov .q (.mem {base := some .rdx}) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1349
  all_goals try rfl

def inst1352 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem at_inst1352 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1352) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst1352 s) := by
  apply wrapperAt e.geometry (size os _) 1352 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1352
  all_goals try rfl

end Quic.StreamOut.X86_64
