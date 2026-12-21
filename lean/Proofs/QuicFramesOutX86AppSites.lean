import Proofs.QuicFramesOutX86AppBack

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

def inst1042 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbx},rip := s.rip+3}

theorem at_inst1042 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1042) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩] s (inst1042 s) := by
  apply wrapperAt e.geometry (size os _) 1042 ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1042
  all_goals try rfl

def inst1045 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax - s.regs.r15},flags := Flags.sub .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst1045 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1045) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (inst1045 s) := by
  apply wrapperAt e.geometry (size os _) 1045 ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1045
  all_goals try rfl

def inst1048 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rax,rip := s.rip+5}

theorem at_inst1048 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1048) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp,disp := 32}) (.reg .rax), 5⟩] s (inst1048 s) := by
  apply wrapperAt e.geometry (size os _) 1048 ⟨.mov .q (.mem {base := some .rsp,disp := 32}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1048
  all_goals try rfl

def inst1053 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q s.regs.r14},rip := s.rip+3}

theorem at_inst1053 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1053) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r14}), 3⟩] s (inst1053 s) := by
  apply wrapperAt e.geometry (size os _) 1053 ⟨.mov .q (.reg .rax) (.mem {base := some .r14}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1053
  all_goals try rfl

def inst1056 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rax,rip := s.rip+5}

theorem at_inst1056 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1056) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp,disp := 40}) (.reg .rax), 5⟩] s (inst1056 s) := by
  apply wrapperAt e.geometry (size os _) 1056 ⟨.mov .q (.mem {base := some .rsp,disp := 40}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1056
  all_goals try rfl

def inst1061 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13},rip := s.rip+3}

theorem at_inst1061 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1061) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (inst1061 s) := by
  apply wrapperAt e.geometry (size os _) 1061 ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1061
  all_goals try rfl

def inst1064 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax - s.regs.r12},flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst1064 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1064) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩] s (inst1064 s) := by
  apply wrapperAt e.geometry (size os _) 1064 ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1064
  all_goals try rfl

def inst1067 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rax,rip := s.rip+5}

theorem at_inst1067 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1067) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp,disp := 48}) (.reg .rax), 5⟩] s (inst1067 s) := by
  apply wrapperAt e.geometry (size os _) 1067 ⟨.mov .q (.mem {base := some .rsp,disp := 48}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1067
  all_goals try rfl

def inst1072 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r12},rip := s.rip+3}

theorem at_inst1072 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1072) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩] s (inst1072 s) := by
  apply wrapperAt e.geometry (size os _) 1072 ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1072
  all_goals try rfl

def inst1075 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := s.regs.rax &&& 7},flags := Flags.logic .d (s.regs.rax &&& 7) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst1075 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1075) :
    Path engine os.profile a.b [observe s ⟨.bin .and .d (.reg .rax) (.imm 7), 3⟩] s (inst1075 s) := by
  apply wrapperAt e.geometry (size os _) 1075 ⟨.bin .and .d (.reg .rax) (.imm 7), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1075
  all_goals try congr 1 <;> bv_decide
  all_goals try rfl

def inst1078 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rax,rip := s.rip+5}

theorem at_inst1078 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1078) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp,disp := 56}) (.reg .rax), 5⟩] s (inst1078 s) := by
  apply wrapperAt e.geometry (size os _) 1078 ⟨.mov .q (.mem {base := some .rsp,disp := 56}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1078
  all_goals try rfl

def inst1083 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst1083 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1083) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst1083 s) := by
  apply wrapperAt e.geometry (size os _) 1083 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1083
  all_goals try rfl

def inst1086 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst1086 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1086) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp,disp := 32}, 5⟩] s (inst1086 s) := by
  apply wrapperAt e.geometry (size os _) 1086 ⟨.lea .q .rsi {base := some .rsp,disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1086
  all_goals try rfl

def inst1091 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q s.regs.rsp},rip := s.rip+4}

theorem at_inst1091 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1091) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩] s (inst1091 s) := by
  apply wrapperAt e.geometry (size os _) 1091 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1091
  all_goals try rfl

def inst1095 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r12},rip := s.rip+3}

theorem at_inst1095 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1095) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩] s (inst1095 s) := by
  apply wrapperAt e.geometry (size os _) 1095 ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1095
  all_goals try rfl

def inst1098 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx &&& 18446744073709551608},flags := Flags.logic .q (s.regs.rcx &&& 18446744073709551608) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst1098 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1098) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.reg .rcx) (.imm (-8)), 4⟩] s (inst1098 s) := by
  apply wrapperAt e.geometry (size os _) 1098 ⟨.bin .and .q (.reg .rcx) (.imm (-8)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1098
  all_goals try rfl

def inst1102 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+64},rip := s.rip+5}

theorem at_inst1102 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1102) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp,disp := 64}, 5⟩] s (inst1102 s) := by
  apply wrapperAt e.geometry (size os _) 1102 ⟨.lea .q .r8 {base := some .rsp,disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1102
  all_goals try rfl

def inst1112 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12 + s.mem.readSize .q (s.regs.rsp+64)},flags := Flags.add .q s.regs.r12 (s.mem.readSize .q (s.regs.rsp+64)) s.flags,rip := s.rip+5}

theorem at_inst1112 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1112) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .r12) (.mem {base := some .rsp,disp := 64}), 5⟩] s (inst1112 s) := by
  apply wrapperAt e.geometry (size os _) 1112 ⟨.bin .add .q (.reg .r12) (.mem {base := some .rsp,disp := 64}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1112
  all_goals try rfl

end Quic.FramesOut.X86_64
