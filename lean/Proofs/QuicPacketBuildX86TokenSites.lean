import Proofs.QuicPacketBuildX86SizeCopy

namespace Quic.PacketBuild.X86_64

open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

def inst316 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi},rip := s.rip+3}

theorem at_inst316 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 316) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (inst316 s) := by
  apply wrapperAt e.geometry (size os _) 316 ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst316
  all_goals try rfl

def inst319 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rax,rip := s.rip+5}

theorem at_inst319 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 319) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩] s (inst319 s) := by
  apply wrapperAt e.geometry (size os _) 319 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst319
  all_goals try rfl

def inst324 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+16)) 0 s.flags,rip := s.rip+6}

theorem at_inst324 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 324) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 6⟩] s (inst324 s) := by
  apply wrapperAt e.geometry (size os _) 324 ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst324
  all_goals try rfl

def inst330 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+31) else {s with rip := s.rip+2}

theorem at_inst330 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 330) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 31, 2⟩] s (inst330 s) := by
  apply wrapperAt e.geometry (size os _) 330 ⟨.jcc .e 31, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst330
  all_goals try rfl

def inst332 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax},rip := s.rip+3}

theorem at_inst332 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 332) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩] s (inst332 s) := by
  apply wrapperAt e.geometry (size os _) 332 ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst332
  all_goals try rfl

def inst335 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rbx+328)},rip := s.rip+7}

theorem at_inst335 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 335) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 328}), 7⟩] s (inst335 s) := by
  apply wrapperAt e.geometry (size os _) 335 ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 328}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst335
  all_goals try rfl

def inst342 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsi+s.regs.r15},flags := Flags.add .q s.regs.rsi s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst342 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 342) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩] s (inst342 s) := by
  apply wrapperAt e.geometry (size os _) 342 ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst342
  all_goals try rfl

def inst345 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst345 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 345) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst345 s) := by
  apply wrapperAt e.geometry (size os _) 345 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst345
  all_goals try rfl

def inst350 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx},rip := s.rip+3}

theorem at_inst350 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 350) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst350 s) := by
  apply wrapperAt e.geometry (size os _) 350 ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst350
  all_goals try rfl

def inst355 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi},rip := s.rip+3}

theorem at_inst355 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 355) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (inst355 s) := by
  apply wrapperAt e.geometry (size os _) 355 ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst355
  all_goals try rfl

def inst358 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rax,rip := s.rip+5}

theorem at_inst358 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 358) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩] s (inst358 s) := by
  apply wrapperAt e.geometry (size os _) 358 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst358
  all_goals try rfl

end Quic.PacketBuild.X86_64
