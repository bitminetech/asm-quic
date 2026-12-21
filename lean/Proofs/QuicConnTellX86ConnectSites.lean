import Proofs.QuicConnTellX86Epilogue

namespace Quic.ConnTell.X86_64

open X86
open Quic.Baseline Quic.ConnTell.Registered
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

def inst68 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst68 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 68) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst68 s) := by
  apply wrapperAt e.geometry (size os _) 68 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst68
  all_goals try rfl

def inst71 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12},rip := s.rip+3}

theorem at_inst71 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 71) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩] s (inst71 s) := by
  apply wrapperAt e.geometry (size os _) 71 ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst71
  all_goals try rfl

def inst74 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+32)},rip := s.rip+5}

theorem at_inst74 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 74) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (inst74 s) := by
  apply wrapperAt e.geometry (size os _) 74 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst74
  all_goals try rfl

def inst84 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+32))},rip := s.rip+5}

theorem at_inst84 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 84) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩] s (inst84 s) := by
  apply wrapperAt e.geometry (size os _) 84 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst84
  all_goals try rfl

def inst89 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 216 s.flags,rip := s.rip+6}

theorem at_inst89 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 89) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 216), 6⟩] s (inst89 s) := by
  apply wrapperAt e.geometry (size os _) 89 ⟨.bin .cmp .q (.reg .rax) (.imm 216), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst89
  all_goals try rfl

def inst95 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+568) else {s with rip := s.rip+6}

theorem at_inst95 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 95) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 568, 6⟩] s (inst95 s) := by
  apply wrapperAt e.geometry (size os _) 95 ⟨.jcc .b 568, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst95
  all_goals try rfl

def inst101 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := 3},rip := s.rip+5}

theorem at_inst101 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 101) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdi) (.imm 3), 5⟩] s (inst101 s) := by
  apply wrapperAt e.geometry (size os _) 101 ⟨.mov .d (.reg .rdi) (.imm 3), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst101
  all_goals try rfl

def inst106 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 216},rip := s.rip+5}

theorem at_inst106 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 106) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rsi) (.imm 216), 5⟩] s (inst106 s) := by
  apply wrapperAt e.geometry (size os _) 106 ⟨.mov .d (.reg .rsi) (.imm 216), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst106
  all_goals try rfl

def inst111 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rdi,rip := s.rip+5}

theorem at_inst111 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 111) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩] s (inst111 s) := by
  apply wrapperAt e.geometry (size os _) 111 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst111
  all_goals try rfl

def inst116 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rsi,rip := s.rip+5}

theorem at_inst116 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 116) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩] s (inst116 s) := by
  apply wrapperAt e.geometry (size os _) 116 ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst116
  all_goals try rfl

def inst121 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r14},rip := s.rip+3}

theorem at_inst121 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 121) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩] s (inst121 s) := by
  apply wrapperAt e.geometry (size os _) 121 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst121
  all_goals try rfl

def inst124 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+64)},rip := s.rip+5}

theorem at_inst124 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 124) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩] s (inst124 s) := by
  apply wrapperAt e.geometry (size os _) 124 ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst124
  all_goals try rfl

def inst129 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+80)},rip := s.rip+5}

theorem at_inst129 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 129) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩] s (inst129 s) := by
  apply wrapperAt e.geometry (size os _) 129 ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst129
  all_goals try rfl

def inst139 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst139 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 139) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst139 s) := by
  apply wrapperAt e.geometry (size os _) 139 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst139
  all_goals try rfl

def inst142 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+521) else {s with rip := s.rip+6}

theorem at_inst142 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 142) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 521, 6⟩] s (inst142 s) := by
  apply wrapperAt e.geometry (size os _) 142 ⟨.jcc .ne 521, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst142
  all_goals try rfl

def inst148 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+80))},rip := s.rip+5}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 148) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) 148 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst148
  all_goals try rfl

def inst153 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax+s.regs.r14)},flags := Flags.add .q s.regs.rax s.regs.r14 s.flags,rip := s.rip+3}

theorem at_inst153 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 153) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩] s (inst153 s) := by
  apply wrapperAt e.geometry (size os _) 153 ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst153
  all_goals try rfl

def inst156 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rax},rip := s.rip+3}

theorem at_inst156 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 156) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩] s (inst156 s) := by
  apply wrapperAt e.geometry (size os _) 156 ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst156
  all_goals try rfl

def inst159 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r15},rip := s.rip+3}

theorem at_inst159 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 159) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩] s (inst159 s) := by
  apply wrapperAt e.geometry (size os _) 159 ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst159
  all_goals try rfl

def inst162 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx},rip := s.rip+3}

theorem at_inst162 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 162) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩] s (inst162 s) := by
  apply wrapperAt e.geometry (size os _) 162 ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst162
  all_goals try rfl

def inst165 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rbp+16)},rip := s.rip+4}

theorem at_inst165 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 165) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rbp, disp := 16}, 4⟩] s (inst165 s) := by
  apply wrapperAt e.geometry (size os _) 165 ⟨.lea .q .rdx {base := some .rbp, disp := 16}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst165
  all_goals try rfl

end Quic.ConnTell.X86_64
