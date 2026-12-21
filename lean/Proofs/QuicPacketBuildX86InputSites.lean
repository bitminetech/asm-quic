import Proofs.QuicPacketBuildX86AtSpace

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

def inst14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r15 := s.regs.rdi},rip := s.rip+3}

theorem at_inst14 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 14) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩] s (inst14 s) := by
  apply wrapperAt e.geometry (size os _) 14 ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst14
  all_goals try rfl

def inst17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.mem.readSize .q s.regs.rsi},rip := s.rip+3}

theorem at_inst17 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 17) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩] s (inst17 s) := by
  apply wrapperAt e.geometry (size os _) 17 ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst17
  all_goals try rfl

def inst20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rbx+s.regs.r15},flags := Flags.add .q s.regs.rbx s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst20 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 20) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩] s (inst20 s) := by
  apply wrapperAt e.geometry (size os _) 20 ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst20
  all_goals try rfl

def inst23 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.mem.readSize .q (s.regs.rsi+8)},rip := s.rip+4}

theorem at_inst23 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 23) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩] s (inst23 s) := by
  apply wrapperAt e.geometry (size os _) 23 ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst23
  all_goals try rfl

def inst27 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rsi+16)},rip := s.rip+4}

theorem at_inst27 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 27) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩] s (inst27 s) := by
  apply wrapperAt e.geometry (size os _) 27 ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst27
  all_goals try rfl

def inst31 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rdx},rip := s.rip+3}

theorem at_inst31 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 31) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩] s (inst31 s) := by
  apply wrapperAt e.geometry (size os _) 31 ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst31
  all_goals try rfl

def inst34 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r14 := s.regs.rcx},rip := s.rip+3}

theorem at_inst34 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 34) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩] s (inst34 s) := by
  apply wrapperAt e.geometry (size os _) 34 ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst34
  all_goals try rfl

def inst37 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) s.regs.rbp,rip := s.rip+5}

theorem at_inst37 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 37) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rbp), 5⟩] s (inst37 s) := by
  apply wrapperAt e.geometry (size os _) 37 ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rbp), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst37
  all_goals try rfl

def inst42 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+80},rip := s.rip+5}

theorem at_inst42 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 42) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 80}, 5⟩] s (inst42 s) := by
  apply wrapperAt e.geometry (size os _) 42 ⟨.lea .q .rdi {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst42
  all_goals try rfl

def inst47 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+88},rip := s.rip+5}

theorem at_inst47 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 47) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩] s (inst47 s) := by
  apply wrapperAt e.geometry (size os _) 47 ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst47
  all_goals try rfl

end Quic.PacketBuild.X86_64
