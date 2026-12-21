import Proofs.QuicFramesOutCryptoCommit
import Proofs.QuicFramesOutX86ThroughMark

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

def inst960 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+112)},rip := s.rip+5}

theorem at_inst960 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 960) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp,disp := 112}), 5⟩] s (inst960 s) := by
  apply wrapperAt e.geometry (size os _) 960 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp,disp := 112}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst960
  all_goals try rfl

def inst965 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+120)},rip := s.rip+5}

theorem at_inst965 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 965) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp,disp := 120}), 5⟩] s (inst965 s) := by
  apply wrapperAt e.geometry (size os _) 965 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp,disp := 120}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst965
  all_goals try rfl

def inst970 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rcx+s.regs.rdx},rip := s.rip+4}

theorem at_inst970 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 970) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rcx,index := some .rdx}, 4⟩] s (inst970 s) := by
  apply wrapperAt e.geometry (size os _) 970 ⟨.lea .q .r8 {base := some .rcx,index := some .rdx}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst970
  all_goals try rfl

def inst974 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+384) s.regs.r8,rip := s.rip+7}

theorem at_inst974 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 974) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14, disp := 384}) (.reg .r8), 7⟩] s (inst974 s) := by
  apply wrapperAt e.geometry (size os _) 974 ⟨.mov .q (.mem {base := some .r14, disp := 384}) (.reg .r8), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst974
  all_goals try rfl

def inst981 (s : Cpu) : Cpu :=
  {s with oracle := s.undefBit.2.undefBit.2.undefBit.2.oracle,regs := {s.regs with rdx := s.regs.rdx <<< 48}, flags := Flags.shiftFlags .shl .q s.regs.rdx (s.regs.rdx <<< 48) 48 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst981 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 981) :
    Path engine os.profile a.b [observe s ⟨.shift .shl .q (.reg .rdx) (.imm8 48), 4⟩] s (inst981 s) := by
  apply wrapperAt e.geometry (size os _) 981 ⟨.shift .shl .q (.reg .rdx) (.imm8 48), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst981
  all_goals try rfl

def inst985 (s : Cpu) : Cpu :=
  {s with oracle := s.undefBit.2.oracle,regs := {s.regs with rdx := s.regs.rdx ||| s.regs.rcx},flags := Flags.logic .q (s.regs.rdx ||| s.regs.rcx) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst985 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 985) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.reg .rdx) (.reg .rcx), 3⟩] s (inst985 s) := by
  apply wrapperAt e.geometry (size os _) 985 ⟨.bin .or .q (.reg .rdx) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst985
  all_goals try rfl

def inst988 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+112) 1,rip := s.rip+9}

theorem at_inst988 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 988) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.imm 1), 9⟩] s (inst988 s) := by
  apply wrapperAt e.geometry (size os _) 988 ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.imm 1), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst988
  all_goals try rfl

def inst997 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+120) s.regs.rdx,rip := s.rip+5}

theorem at_inst997 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 997) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .rdx), 5⟩] s (inst997 s) := by
  apply wrapperAt e.geometry (size os _) 997 ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .rdx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst997
  all_goals try rfl

def inst1002 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+0)},rip := s.rip+4}

theorem at_inst1002 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1002) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp,disp := 0}), 4⟩] s (inst1002 s) := by
  apply wrapperAt e.geometry (size os _) 1002 ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp,disp := 0}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1002
  all_goals try rfl

def inst1006 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+112},rip := s.rip+5}

theorem at_inst1006 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1006) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp,disp := 112}, 5⟩] s (inst1006 s) := by
  apply wrapperAt e.geometry (size os _) 1006 ⟨.lea .q .rsi {base := some .rsp,disp := 112}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1006
  all_goals try rfl

def inst1016 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+0)},rip := s.rip+4}

theorem at_inst1016 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1016) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp,disp := 0}), 4⟩] s (inst1016 s) := by
  apply wrapperAt e.geometry (size os _) 1016 ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp,disp := 0}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1016
  all_goals try rfl

def inst1020 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+40},flags := Flags.add .q s.regs.rdi 40 s.flags,rip := s.rip+4}

theorem at_inst1020 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1020) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rdi) (.imm 40), 4⟩] s (inst1020 s) := by
  apply wrapperAt e.geometry (size os _) 1020 ⟨.bin .add .q (.reg .rdi) (.imm 40), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1020
  all_goals try rfl

def inst1217 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+0)},rip := s.rip+4}

theorem at_inst1217 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1217) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp,disp := 0}), 4⟩] s (inst1217 s) := by
  apply wrapperAt e.geometry (size os _) 1217 ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp,disp := 0}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1217
  all_goals try rfl

def inst1221 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+40},flags := Flags.add .q s.regs.rdi 40 s.flags,rip := s.rip+4}

theorem at_inst1221 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1221) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rdi) (.imm 40), 4⟩] s (inst1221 s) := by
  apply wrapperAt e.geometry (size os _) 1221 ⟨.bin .add .q (.reg .rdi) (.imm 40), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1221
  all_goals try rfl

end Quic.FramesOut.X86_64
