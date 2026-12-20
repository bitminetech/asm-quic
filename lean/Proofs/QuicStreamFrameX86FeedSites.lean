import Proofs.QuicStreamFrameX86Walk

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

def inst361 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+16},rip := s.rip+5}

theorem at_inst361 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 361) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩] s (inst361 s) := by
  apply wrapperAt e.geometry (size os _) 361 ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst361
  all_goals try rfl

def inst366 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+8)},rip := s.rip+5}

theorem at_inst366 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 366) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩] s (inst366 s) := by
  apply wrapperAt e.geometry (size os _) 366 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst366
  all_goals try rfl

def inst373 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst373 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 373) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst373 s) := by
  apply wrapperAt e.geometry (size os _) 373 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst373
  all_goals try rfl

def inst378 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+24)},rip := s.rip+5}

theorem at_inst378 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 378) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩] s (inst378 s) := by
  apply wrapperAt e.geometry (size os _) 378 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst378
  all_goals try rfl

end Quic.StreamFrame.X86_64
