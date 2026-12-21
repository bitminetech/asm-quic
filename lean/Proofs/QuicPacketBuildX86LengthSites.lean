import Proofs.QuicPacketBuildReserve
import Proofs.QuicPacketBuildX86Short
import Proofs.QuicPacketBuildX86TokenCopy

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

def inst363 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+8)},rip := s.rip+5}

theorem at_inst363 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 363) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩] s (inst363 s) := by
  apply wrapperAt e.geometry (size os _) 363 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst363
  all_goals try rfl

def inst368 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rax},rip := s.rip+3}

theorem at_inst368 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 368) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩] s (inst368 s) := by
  apply wrapperAt e.geometry (size os _) 368 ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst368
  all_goals try rfl

def inst371 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.r13},flags := Flags.sub .q s.regs.rcx s.regs.r13 s.flags,rip := s.rip+3}

theorem at_inst371 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 371) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .r13), 3⟩] s (inst371 s) := by
  apply wrapperAt e.geometry (size os _) 371 ⟨.bin .sub .q (.reg .rcx) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst371
  all_goals try rfl

def inst374 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+56) s.regs.rcx,rip := s.rip+4}

theorem at_inst374 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 374) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14, disp := 56}) (.reg .rcx), 4⟩] s (inst374 s) := by
  apply wrapperAt e.geometry (size os _) 374 ⟨.mov .q (.mem {base := some .r14, disp := 56}) (.reg .rcx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst374
  all_goals try rfl

def inst378 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+2},flags := Flags.add .q s.regs.rax 2 s.flags,rip := s.rip+4}

theorem at_inst378 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 378) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.imm 2), 4⟩] s (inst378 s) := by
  apply wrapperAt e.geometry (size os _) 378 ⟨.bin .add .q (.reg .rax) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst378
  all_goals try rfl

def inst382 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rax,rip := s.rip+5}

theorem at_inst382 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 382) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩] s (inst382 s) := by
  apply wrapperAt e.geometry (size os _) 382 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst382
  all_goals try rfl

def inst387 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+39)

theorem at_inst387 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 387) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 39), 2⟩] s (inst387 s) := by
  apply wrapperAt e.geometry (size os _) 387 ⟨.jmp (.rel 39), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst387
  all_goals try rfl

end Quic.PacketBuild.X86_64
