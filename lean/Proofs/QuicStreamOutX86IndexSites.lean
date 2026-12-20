import Proofs.QuicStreamOutX86Invoke

namespace Quic.StreamOut.X86_64

open X86
open Quic.Baseline Quic.StreamOut.Registered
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
  {s with regs := {s.regs with r14 := s.regs.rdx},rip := s.rip+3}

theorem at_inst17 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 17) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r14) (.reg .rdx), 3⟩] s (inst17 s) := by
  apply wrapperAt e.geometry (size os _) 17 ⟨.mov .q (.reg .r14) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst17
  all_goals try rfl

def inst20 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) s.regs.r8,rip := s.rip+5}

theorem at_inst20 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 20) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .r8), 5⟩] s (inst20 s) := by
  apply wrapperAt e.geometry (size os _) 20 ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .r8), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst20
  all_goals try rfl

def inst25 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rsi+32)},rip := s.rip+4}

theorem at_inst25 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 25) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 32}), 4⟩] s (inst25 s) := by
  apply wrapperAt e.geometry (size os _) 25 ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 32}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst25
  all_goals try rfl

def inst29 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12+s.regs.rcx},flags := Flags.add .q s.regs.r12 s.regs.rcx s.flags,rip := s.rip+3}

theorem at_inst29 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 29) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .r12) (.reg .rcx), 3⟩] s (inst29 s) := by
  apply wrapperAt e.geometry (size os _) 29 ⟨.bin .add .q (.reg .r12) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst29
  all_goals try rfl

def inst32 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+104) s.regs.r12,rip := s.rip+5}

theorem at_inst32 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 32) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r12), 5⟩] s (inst32 s) := by
  apply wrapperAt e.geometry (size os _) 32 ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r12), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst32
  all_goals try rfl

def inst37 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rsi+24)},rip := s.rip+4}

theorem at_inst37 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 37) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 24}), 4⟩] s (inst37 s) := by
  apply wrapperAt e.geometry (size os _) 37 ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 24}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst37
  all_goals try rfl

def inst41 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.r13+s.regs.r12},flags := Flags.add .q s.regs.r13 s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst41 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 41) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .r13) (.reg .r12), 3⟩] s (inst41 s) := by
  apply wrapperAt e.geometry (size os _) 41 ⟨.bin .add .q (.reg .r13) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst41
  all_goals try rfl

def inst44 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsi+16)},rip := s.rip+4}

theorem at_inst44 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 44) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩] s (inst44 s) := by
  apply wrapperAt e.geometry (size os _) 44 ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst44
  all_goals try rfl

def inst48 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+112) s.regs.rax,rip := s.rip+5}

theorem at_inst48 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 48) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rax), 5⟩] s (inst48 s) := by
  apply wrapperAt e.geometry (size os _) 48 ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst48
  all_goals try rfl

def inst53 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.mem.readSize .q (s.regs.rsi+8)},rip := s.rip+4}

theorem at_inst53 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 53) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi, disp := 8}), 4⟩] s (inst53 s) := by
  apply wrapperAt e.geometry (size os _) 53 ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst53
  all_goals try rfl

def inst57 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rbx+s.regs.r15},flags := Flags.add .q s.regs.rbx s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst57 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 57) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩] s (inst57 s) := by
  apply wrapperAt e.geometry (size os _) 57 ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst57
  all_goals try rfl

def inst60 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.mem.readSize .q (s.regs.rsi)},rip := s.rip+3}

theorem at_inst60 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 60) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩] s (inst60 s) := by
  apply wrapperAt e.geometry (size os _) 60 ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst60
  all_goals try rfl

def inst63 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbp+s.regs.r15},flags := Flags.add .q s.regs.rbp s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst63 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 63) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩] s (inst63 s) := by
  apply wrapperAt e.geometry (size os _) 63 ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst63
  all_goals try rfl

def inst66 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbp},rip := s.rip+3}

theorem at_inst66 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 66) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩] s (inst66 s) := by
  apply wrapperAt e.geometry (size os _) 66 ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst66
  all_goals try rfl

def inst69 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r15},flags := Flags.sub .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst69 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 69) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩] s (inst69 s) := by
  apply wrapperAt e.geometry (size os _) 69 ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst69
  all_goals try rfl

def inst72 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rax,rip := s.rip+5}

theorem at_inst72 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 72) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩] s (inst72 s) := by
  apply wrapperAt e.geometry (size os _) 72 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst72
  all_goals try rfl

def inst77 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15+928},rip := s.rip+7}

theorem at_inst77 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 77) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩] s (inst77 s) := by
  apply wrapperAt e.geometry (size os _) 77 ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst77
  all_goals try rfl

def inst84 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32},rip := s.rip+5}

theorem at_inst84 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 84) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩] s (inst84 s) := by
  apply wrapperAt e.geometry (size os _) 84 ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst84
  all_goals try rfl

def inst89 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+40},rip := s.rip+5}

theorem at_inst89 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 89) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩] s (inst89 s) := by
  apply wrapperAt e.geometry (size os _) 89 ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst89
  all_goals try rfl

end Quic.StreamOut.X86_64
