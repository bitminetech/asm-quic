import Proofs.QuicFramesOutX86Byte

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

def inst313 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 1024) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst313 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 313) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 1024), 8⟩] s (inst313 s) := by
  apply wrapperAt e.geometry (size os _) 313 ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 1024), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst313
  all_goals try rfl

def inst321 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+27) else {s with rip := s.rip+2}

theorem at_inst321 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 321) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 27, 2⟩] s (inst321 s) := by
  apply wrapperAt e.geometry (size os _) 321 ⟨.jcc .e 27, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst321
  all_goals try rfl

def inst323 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rbp 2 s.flags,rip := s.rip+4}

theorem at_inst323 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 323) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩] s (inst323 s) := by
  apply wrapperAt e.geometry (size os _) 323 ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst323
  all_goals try rfl

def inst327 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+7) else {s with rip := s.rip+2}

theorem at_inst327 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 327) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 7, 2⟩] s (inst327 s) := by
  apply wrapperAt e.geometry (size os _) 327 ⟨.jcc .ne 7, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst327
  all_goals try rfl

def inst329 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 29,rip := s.rip+5}

theorem at_inst329 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 329) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.imm 29), 5⟩] s (inst329 s) := by
  apply wrapperAt e.geometry (size os _) 329 ⟨.mov .b (.mem {base := some .r12}) (.imm 29), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst329
  all_goals try rfl

def inst334 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+19)

theorem at_inst334 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 334) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 19), 2⟩] s (inst334 s) := by
  apply wrapperAt e.geometry (size os _) 334 ⟨.jmp (.rel 19), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst334
  all_goals try rfl

def inst336 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d s.regs.r12 3100,rip := s.rip+8}

theorem at_inst336 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 336) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.mem {base := some .r12}) (.imm 3100), 8⟩] s (inst336 s) := by
  apply wrapperAt e.geometry (size os _) 336 ⟨.mov .d (.mem {base := some .r12}) (.imm 3100), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst336
  all_goals try rfl

def inst344 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+4},flags := Flags.add .q s.regs.r12 4 s.flags,rip := s.rip+4}

theorem at_inst344 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 344) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .r12) (.imm 4), 4⟩] s (inst344 s) := by
  apply wrapperAt e.geometry (size os _) 344 ⟨.bin .add .q (.reg .r12) (.imm 4), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst344
  all_goals try rfl

def inst348 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+107)

theorem at_inst348 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 348) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 107), 2⟩] s (inst348 s) := by
  apply wrapperAt e.geometry (size os _) 348 ⟨.jmp (.rel 107), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst348
  all_goals try rfl

def inst350 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b s.regs.r12 28,rip := s.rip+5}

theorem at_inst350 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 350) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .r12}) (.imm 28), 5⟩] s (inst350 s) := by
  apply wrapperAt e.geometry (size os _) 350 ⟨.mov .b (.mem {base := some .r12}) (.imm 28), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst350
  all_goals try rfl

end Quic.FramesOut.X86_64
