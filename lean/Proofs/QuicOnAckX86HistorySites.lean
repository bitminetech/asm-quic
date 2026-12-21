import Proofs.QuicOnAckX86Prologue

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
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

def inst166 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := (s.mem.readSize .q (s.regs.rbx+2192))},rip := s.rip+7}

theorem at_inst166 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 166) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r9) (.mem {base := some .rbx, disp := 2192}), 7⟩] s (inst166 s) := by
  apply wrapperAt e.geometry (size os _) 166 ⟨.mov .q (.reg .r9) (.mem {base := some .rbx, disp := 2192}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst166
  all_goals try rfl

def inst173 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.r9 s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst173 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 173) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩] s (inst173 s) := by
  apply wrapperAt e.geometry (size os _) 173 ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst173
  all_goals try rfl

def inst176 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+132) else {s with rip := s.rip+6}

theorem at_inst176 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 176) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 132, 6⟩] s (inst176 s) := by
  apply wrapperAt e.geometry (size os _) 176 ⟨.jcc .e 132, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst176
  all_goals try rfl

def inst182 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rbx+2200))},rip := s.rip+7}

theorem at_inst182 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 182) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2200}), 7⟩] s (inst182 s) := by
  apply wrapperAt e.geometry (size os _) 182 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2200}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst182
  all_goals try rfl

def inst189 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rax := (s.regs.rax <<< 7)},flags := Flags.shiftFlags .shl .q s.regs.rax (s.regs.rax <<< 7) 7 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst189 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 189) :
    Path engine os.profile a.b [observe s ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩] s (inst189 s) := by
  apply wrapperAt e.geometry (size os _) 189 ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst189
  all_goals try rfl

def inst193 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax+s.regs.r9)},flags := Flags.add .q s.regs.rax s.regs.r9 s.flags,rip := s.rip+3}

theorem at_inst193 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 193) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .r9), 3⟩] s (inst193 s) := by
  apply wrapperAt e.geometry (size os _) 193 ⟨.bin .add .q (.reg .rax) (.reg .r9), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst193
  all_goals try rfl

def inst196 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax+s.regs.r15)},flags := Flags.add .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst196 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 196) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩] s (inst196 s) := by
  apply wrapperAt e.geometry (size os _) 196 ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst196
  all_goals try rfl

def inst199 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.mem.readSize .q (s.regs.rax+16))},rip := s.rip+4}

theorem at_inst199 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 199) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rax, disp := 16}), 4⟩] s (inst199 s) := by
  apply wrapperAt e.geometry (size os _) 199 ⟨.mov .q (.reg .rdi) (.mem {base := some .rax, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst199
  all_goals try rfl

def inst203 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q s.regs.rax)},rip := s.rip+3}

theorem at_inst203 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 203) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rax}), 3⟩] s (inst203 s) := by
  apply wrapperAt e.geometry (size os _) 203 ⟨.mov .q (.reg .rax) (.mem {base := some .rax}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst203
  all_goals try rfl

def inst206 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax+s.regs.r15)},flags := Flags.add .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst206 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 206) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩] s (inst206 s) := by
  apply wrapperAt e.geometry (size os _) 206 ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst206
  all_goals try rfl

def inst209 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rdi s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst209 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 209) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩] s (inst209 s) := by
  apply wrapperAt e.geometry (size os _) 209 ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst209
  all_goals try rfl

def inst212 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+100) else {s with rip := s.rip+2}

theorem at_inst212 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 212) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 100, 2⟩] s (inst212 s) := by
  apply wrapperAt e.geometry (size os _) 212 ⟨.jcc .e 100, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst212
  all_goals try rfl

def inst214 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.mem.readSize .q (s.regs.rax+16))},rip := s.rip+4}

theorem at_inst214 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 214) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 16}), 4⟩] s (inst214 s) := by
  apply wrapperAt e.geometry (size os _) 214 ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst214
  all_goals try rfl

def inst218 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := (Value.trunc .d (Value.trunc .d s.regs.rcx &&& 3))},flags := Flags.logic .d (Value.trunc .d s.regs.rcx &&& 3) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst218 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 218) :
    Path engine os.profile a.b [observe s ⟨.bin .and .d (.reg .rcx) (.imm 3), 3⟩] s (inst218 s) := by
  apply wrapperAt e.geometry (size os _) 218 ⟨.bin .and .d (.reg .rcx) (.imm 3), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst218
  all_goals try rfl

def inst221 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.rbp s.flags,rip := s.rip+3}

theorem at_inst221 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 221) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .rbp), 3⟩] s (inst221 s) := by
  apply wrapperAt e.geometry (size os _) 221 ⟨.bin .cmp .q (.reg .rcx) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst221
  all_goals try rfl

def inst224 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+79) else {s with rip := s.rip+2}

theorem at_inst224 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 224) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 79, 2⟩] s (inst224 s) := by
  apply wrapperAt e.geometry (size os _) 224 ⟨.jcc .ne 79, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst224
  all_goals try rfl

def inst226 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.mem.readSize .q s.regs.rax)},rip := s.rip+3}

theorem at_inst226 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 226) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rax}), 3⟩] s (inst226 s) := by
  apply wrapperAt e.geometry (size os _) 226 ⟨.mov .q (.reg .rdx) (.mem {base := some .rax}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst226
  all_goals try rfl

def inst229 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r8 := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst229 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 229) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩] s (inst229 s) := by
  apply wrapperAt e.geometry (size os _) 229 ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst229
  all_goals try rfl

end Quic.OnAck.X86_64
