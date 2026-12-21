import Proofs.QuicStreamTellX86Completion

namespace Quic.StreamTell.X86_64

open X86
open Quic.Baseline Quic.StreamTell.Registered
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

def inst1029 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+2176)},rip := s.rip+7}

theorem at_inst1029 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1029) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2176}), 7⟩] s (inst1029 s) := by
  apply wrapperAt e.geometry (size os _) 1029 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2176}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1029
  all_goals try rfl

def inst1036 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+1},flags := Flags.inc .q s.regs.rax s.flags,rip := s.rip+3}

theorem at_inst1036 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1036) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .rax), 3⟩] s (inst1036 s) := by
  apply wrapperAt e.geometry (size os _) 1036 ⟨.un .inc .q (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1036
  all_goals try rfl

def inst1039 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+2176) s.regs.rax,rip := s.rip+7}

theorem at_inst1039 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1039) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 2176}) (.reg .rax), 7⟩] s (inst1039 s) := by
  apply wrapperAt e.geometry (size os _) 1039 ⟨.mov .q (.mem {base := some .rbx, disp := 2176}) (.reg .rax), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1039
  all_goals try rfl

def inst1046 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r15+136)},rip := s.rip+7}

theorem at_inst1046 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1046) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r15, disp := 136}), 7⟩] s (inst1046 s) := by
  apply wrapperAt e.geometry (size os _) 1046 ⟨.mov .q (.reg .rcx) (.mem {base := some .r15, disp := 136}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1046
  all_goals try rfl

def inst1053 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+s.regs.rax},flags := Flags.add .q s.regs.rcx s.regs.rax s.flags,rip := s.rip+3}

theorem at_inst1053 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1053) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rcx) (.reg .rax), 3⟩] s (inst1053 s) := by
  apply wrapperAt e.geometry (size os _) 1053 ⟨.bin .add .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1053
  all_goals try rfl

def inst1056 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 1152921504606846976},rip := s.rip+10}

theorem at_inst1056 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1056) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.imm 1152921504606846976), 10⟩] s (inst1056 s) := by
  apply wrapperAt e.geometry (size os _) 1056 ⟨.mov .q (.reg .rdx) (.imm 1152921504606846976), 10⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1056
  all_goals try rfl

def inst1066 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst1066 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1066) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst1066 s) := by
  apply wrapperAt e.geometry (size os _) 1066 ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1066
  all_goals try rfl

def inst1069 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := if Cc.a.eval s.flags then s.regs.rdx else s.regs.rcx},rip := s.rip+4}

theorem at_inst1069 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1069) :
    Path engine os.profile a.b [observe s ⟨.cmov .a .q .rcx (.reg .rdx), 4⟩] s (inst1069 s) := by
  apply wrapperAt e.geometry (size os _) 1069 ⟨.cmov .a .q .rcx (.reg .rdx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1069
  all_goals try rfl

def inst1073 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rbx+2168)) s.flags,rip := s.rip+7}

theorem at_inst1073 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1073) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rbx, disp := 2168}), 7⟩] s (inst1073 s) := by
  apply wrapperAt e.geometry (size os _) 1073 ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rbx, disp := 2168}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1073
  all_goals try rfl

def inst1080 (s : Cpu) : Cpu :=
  if Cc.be.eval s.flags then s.setRipChecked (s.rip+2+15) else {s with rip := s.rip+2}

theorem at_inst1080 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1080) :
    Path engine os.profile a.b [observe s ⟨.jcc .be 15, 2⟩] s (inst1080 s) := by
  apply wrapperAt e.geometry (size os _) 1080 ⟨.jcc .be 15, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1080
  all_goals try rfl

def inst1082 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+2168) s.regs.rcx,rip := s.rip+7}

theorem at_inst1082 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1082) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 2168}) (.reg .rcx), 7⟩] s (inst1082 s) := by
  apply wrapperAt e.geometry (size os _) 1082 ⟨.mov .q (.mem {base := some .rbx, disp := 2168}) (.reg .rcx), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1082
  all_goals try rfl

def inst1089 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) ||| 256),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) ||| 256) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst1089 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1089) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rbx, disp := 72}) (.imm 256), 8⟩] s (inst1089 s) := by
  apply wrapperAt e.geometry (size os _) 1089 ⟨.bin .or .q (.mem {base := some .rbx, disp := 72}) (.imm 256), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1089
  all_goals try rfl

end Quic.StreamTell.X86_64
