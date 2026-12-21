import Proofs.QuicPacketBuildX86ThroughSpace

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

def inst57 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+88)},rip := s.rip+5}

theorem at_inst57 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 57) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}), 5⟩] s (inst57 s) := by
  apply wrapperAt e.geometry (size os _) 57 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst57
  all_goals try rfl

def inst62 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbx+s.regs.rax},rip := s.rip+4}

theorem at_inst62 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 62) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩] s (inst62 s) := by
  apply wrapperAt e.geometry (size os _) 62 ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst62
  all_goals try rfl

def inst66 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.rax,rip := s.rip+5}

theorem at_inst66 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 66) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩] s (inst66 s) := by
  apply wrapperAt e.geometry (size os _) 66 ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst66
  all_goals try rfl

def inst71 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst71 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 71) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst71 s) := by
  apply wrapperAt e.geometry (size os _) 71 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst71
  all_goals try rfl

def inst74 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 160},rip := s.rip+5}

theorem at_inst74 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 74) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rsi) (.imm 160), 5⟩] s (inst74 s) := by
  apply wrapperAt e.geometry (size os _) 74 ⟨.mov .d (.reg .rsi) (.imm 160), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst74
  all_goals try rfl

def inst79 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) s.regs.rsi,rip := s.rip+5}

theorem at_inst79 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 79) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rsi), 5⟩] s (inst79 s) := by
  apply wrapperAt e.geometry (size os _) 79 ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst79
  all_goals try rfl

def inst84 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+96},rip := s.rip+5}

theorem at_inst84 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 84) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 96}, 5⟩] s (inst84 s) := by
  apply wrapperAt e.geometry (size os _) 84 ⟨.lea .q .rsi {base := some .rsp, disp := 96}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst84
  all_goals try rfl

end Quic.PacketBuild.X86_64
