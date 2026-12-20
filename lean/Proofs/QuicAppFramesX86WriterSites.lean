import Proofs.QuicAppFramesX86WriterPair

namespace Quic.AppFrames.X86_64

open X86
open Quic.Baseline Quic.AppFrames.Registered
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

def inst934 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax - s.regs.r15},flags := Flags.sub .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst934 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 934) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (inst934 s) := by
  apply wrapperAt e.geometry (size os _) 934 ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst934
  all_goals try rfl

def inst937 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rax,rip := s.rip+5}

theorem at_inst937 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 937) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩] s (inst937 s) := by
  apply wrapperAt e.geometry (size os _) 937 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst937
  all_goals try rfl

def inst942 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbx},rip := s.rip+3}

theorem at_inst942 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 942) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩] s (inst942 s) := by
  apply wrapperAt e.geometry (size os _) 942 ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst942
  all_goals try rfl

def inst945 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax - s.regs.r15},flags := Flags.sub .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst945 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 945) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (inst945 s) := by
  apply wrapperAt e.geometry (size os _) 945 ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst945
  all_goals try rfl

def inst948 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rax,rip := s.rip+5}

theorem at_inst948 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 948) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩] s (inst948 s) := by
  apply wrapperAt e.geometry (size os _) 948 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst948
  all_goals try rfl

def inst953 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+112)},rip := s.rip+5}

theorem at_inst953 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 953) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 112}), 5⟩] s (inst953 s) := by
  apply wrapperAt e.geometry (size os _) 953 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 112}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst953
  all_goals try rfl

def inst958 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.rax,rip := s.rip+5}

theorem at_inst958 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 958) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩] s (inst958 s) := by
  apply wrapperAt e.geometry (size os _) 958 ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst958
  all_goals try rfl

def inst963 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13},rip := s.rip+3}

theorem at_inst963 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 963) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (inst963 s) := by
  apply wrapperAt e.geometry (size os _) 963 ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst963
  all_goals try rfl

def inst966 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax - s.regs.r12},flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst966 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 966) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩] s (inst966 s) := by
  apply wrapperAt e.geometry (size os _) 966 ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst966
  all_goals try rfl

def inst969 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rax,rip := s.rip+5}

theorem at_inst969 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 969) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (inst969 s) := by
  apply wrapperAt e.geometry (size os _) 969 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst969
  all_goals try rfl

def inst974 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r12},rip := s.rip+3}

theorem at_inst974 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 974) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩] s (inst974 s) := by
  apply wrapperAt e.geometry (size os _) 974 ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst974
  all_goals try rfl

def inst977 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := s.regs.rax &&& 7},flags := Flags.logic .d (s.regs.rax &&& 7) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst977 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 977) :
    Path engine os.profile a.b [observe s ⟨.bin .and .d (.reg .rax) (.imm 7), 3⟩] s (inst977 s) := by
  apply wrapperAt e.geometry (size os _) 977 ⟨.bin .and .d (.reg .rax) (.imm 7), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst977
  all_goals try rfl

def inst980 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rax,rip := s.rip+5}

theorem at_inst980 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 980) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩] s (inst980 s) := by
  apply wrapperAt e.geometry (size os _) 980 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst980
  all_goals try rfl

def inst985 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst985 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 985) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst985 s) := by
  apply wrapperAt e.geometry (size os _) 985 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst985
  all_goals try rfl

def inst988 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+8},rip := s.rip+5}

theorem at_inst988 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 988) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩] s (inst988 s) := by
  apply wrapperAt e.geometry (size os _) 988 ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst988
  all_goals try rfl

def inst993 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r14},rip := s.rip+3}

theorem at_inst993 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 993) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩] s (inst993 s) := by
  apply wrapperAt e.geometry (size os _) 993 ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst993
  all_goals try rfl

def inst996 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r12},rip := s.rip+3}

theorem at_inst996 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 996) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩] s (inst996 s) := by
  apply wrapperAt e.geometry (size os _) 996 ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst996
  all_goals try rfl

def inst999 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx &&& (-8)},flags := Flags.logic .q (s.regs.rcx &&& (-8)) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst999 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 999) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.reg .rcx) (.imm (-8)), 4⟩] s (inst999 s) := by
  apply wrapperAt e.geometry (size os _) 999 ⟨.bin .and .q (.reg .rcx) (.imm (-8)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst999
  all_goals try rfl

def inst1003 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+48},rip := s.rip+5}

theorem at_inst1003 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1003) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r8 {base := some .rsp, disp := 48}, 5⟩] s (inst1003 s) := by
  apply wrapperAt e.geometry (size os _) 1003 ⟨.lea .q .r8 {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1003
  all_goals try rfl

def inst1013 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12 + s.mem.readSize .q (s.regs.rsp+48)},flags := Flags.add .q s.regs.r12 (s.mem.readSize .q (s.regs.rsp+48)) s.flags,rip := s.rip+5}

theorem at_inst1013 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1013) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .r12) (.mem {base := some .rsp, disp := 48}), 5⟩] s (inst1013 s) := by
  apply wrapperAt e.geometry (size os _) 1013 ⟨.bin .add .q (.reg .r12) (.mem {base := some .rsp, disp := 48}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1013
  all_goals try rfl

def inst1018 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-156))

theorem at_inst1018 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1018) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-156)), 5⟩] s (inst1018 s) := by
  apply wrapperAt e.geometry (size os _) 1018 ⟨.jmp (.rel (-156)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1018
  all_goals try rfl

end Quic.AppFrames.X86_64
