import Proofs.QuicPacketBuildX86ThroughZero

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

def inst94 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.r14 s.regs.r12,rip := s.rip+3}

theorem at_inst94 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 94) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14}) (.reg .r12), 3⟩] s (inst94 s) := by
  apply wrapperAt e.geometry (size os _) 94 ⟨.mov .q (.mem {base := some .r14}) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst94
  all_goals try rfl

def inst97 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+s.regs.r13},flags := Flags.add .q s.regs.r12 s.regs.r13 s.flags,rip := s.rip+3}

theorem at_inst97 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 97) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .r12) (.reg .r13), 3⟩] s (inst97 s) := by
  apply wrapperAt e.geometry (size os _) 97 ⟨.bin .add .q (.reg .r12) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst97
  all_goals try rfl

def inst100 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+32) s.regs.rbp,rip := s.rip+4}

theorem at_inst100 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 100) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14, disp := 32}) (.reg .rbp), 4⟩] s (inst100 s) := by
  apply wrapperAt e.geometry (size os _) 100 ⟨.mov .q (.mem {base := some .r14, disp := 32}) (.reg .rbp), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst100
  all_goals try rfl

def inst104 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+24)},rip := s.rip+5}

theorem at_inst104 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 104) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩] s (inst104 s) := by
  apply wrapperAt e.geometry (size os _) 104 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst104
  all_goals try rfl

def inst109 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rcx+8)},rip := s.rip+4}

theorem at_inst109 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 109) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx, disp := 8}), 4⟩] s (inst109 s) := by
  apply wrapperAt e.geometry (size os _) 109 ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst109
  all_goals try rfl

def inst113 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+24) s.regs.rcx,rip := s.rip+4}

theorem at_inst113 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 113) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14, disp := 24}) (.reg .rcx), 4⟩] s (inst113 s) := by
  apply wrapperAt e.geometry (size os _) 113 ⟨.mov .q (.mem {base := some .r14, disp := 24}) (.reg .rcx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst113
  all_goals try rfl

def inst117 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem at_inst117 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 117) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩] s (inst117 s) := by
  apply wrapperAt e.geometry (size os _) 117 ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst117
  all_goals try rfl

end Quic.PacketBuild.X86_64
