import Proofs.QuicPacketBuildX86Walk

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

def inst290 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst290 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 290) :
    Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (inst290 s) := by
  apply wrapperAt e.geometry (size os _) 290 ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst290
  all_goals try rfl

def inst292 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+2) else {s with rip := s.rip+2}

theorem at_inst292 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 292) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 2, 2⟩] s (inst292 s) := by
  apply wrapperAt e.geometry (size os _) 292 ⟨.jcc .e 2, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst292
  all_goals try rfl

def inst296 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+64)},rip := s.rip+5}

theorem at_inst296 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 296) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩] s (inst296 s) := by
  apply wrapperAt e.geometry (size os _) 296 ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst296
  all_goals try rfl

def inst301 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+56},rip := s.rip+5}

theorem at_inst301 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 301) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩] s (inst301 s) := by
  apply wrapperAt e.geometry (size os _) 301 ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst301
  all_goals try rfl

def inst306 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+48)},rip := s.rip+5}

theorem at_inst306 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 306) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩] s (inst306 s) := by
  apply wrapperAt e.geometry (size os _) 306 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst306
  all_goals try rfl

def inst311 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx},rip := s.rip+3}

theorem at_inst311 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 311) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst311 s) := by
  apply wrapperAt e.geometry (size os _) 311 ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst311
  all_goals try rfl

end Quic.PacketBuild.X86_64
