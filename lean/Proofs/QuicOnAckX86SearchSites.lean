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

def inst232 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 s.regs.r13 s.flags,rip := s.rip+3}

theorem at_inst232 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 232) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.reg .r13), 3⟩] s (inst232 s) := by
  apply wrapperAt e.geometry (size os _) 232 ⟨.bin .cmp .q (.reg .r8) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst232
  all_goals try rfl

def inst235 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+68) else {s with rip := s.rip+2}

theorem at_inst235 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 235) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 68, 2⟩] s (inst235 s) := by
  apply wrapperAt e.geometry (size os _) 235 ⟨.jcc .ae 68, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst235
  all_goals try rfl

def inst237 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.r8},rip := s.rip+3}

theorem at_inst237 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 237) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩] s (inst237 s) := by
  apply wrapperAt e.geometry (size os _) 237 ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst237
  all_goals try rfl

def inst240 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with r9 := (s.regs.r9 <<< 4)},flags := Flags.shiftFlags .shl .q s.regs.r9 (s.regs.r9 <<< 4) 4 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst240 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 240) :
    Path engine os.profile a.b [observe s ⟨.shift .shl .q (.reg .r9) (.imm8 4), 4⟩] s (inst240 s) := by
  apply wrapperAt e.geometry (size os _) 240 ⟨.shift .shl .q (.reg .r9) (.imm8 4), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst240
  all_goals try rfl

def inst244 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := (s.regs.r9+s.regs.r12)},flags := Flags.add .q s.regs.r9 s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst244 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 244) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .r9) (.reg .r12), 3⟩] s (inst244 s) := by
  apply wrapperAt e.geometry (size os _) 244 ⟨.bin .add .q (.reg .r9) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst244
  all_goals try rfl

def inst247 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := (s.regs.r8+1)},flags := Flags.inc .q s.regs.r8 s.flags,rip := s.rip+3}

theorem at_inst247 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 247) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r8), 3⟩] s (inst247 s) := by
  apply wrapperAt e.geometry (size os _) 247 ⟨.un .inc .q (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst247
  all_goals try rfl

def inst250 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx (s.mem.readSize .q s.regs.r9) s.flags,rip := s.rip+3}

theorem at_inst250 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 250) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .r9}), 3⟩] s (inst250 s) := by
  apply wrapperAt e.geometry (size os _) 250 ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .r9}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst250
  all_goals try rfl

def inst253 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+(-23)) else {s with rip := s.rip+2}

theorem at_inst253 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 253) :
    Path engine os.profile a.b [observe s ⟨.jcc .b (-23), 2⟩] s (inst253 s) := by
  apply wrapperAt e.geometry (size os _) 253 ⟨.jcc .b (-23), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst253
  all_goals try rfl

def inst255 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx (s.mem.readSize .q (s.regs.r9+8)) s.flags,rip := s.rip+4}

theorem at_inst255 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 255) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .r9, disp := 8}), 4⟩] s (inst255 s) := by
  apply wrapperAt e.geometry (size os _) 255 ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .r9, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst255
  all_goals try rfl

def inst259 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+2+(-29)) else {s with rip := s.rip+2}

theorem at_inst259 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 259) :
    Path engine os.profile a.b [observe s ⟨.jcc .a (-29), 2⟩] s (inst259 s) := by
  apply wrapperAt e.geometry (size os _) 259 ⟨.jcc .a (-29), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst259
  all_goals try rfl

def inst261 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := Value.trunc .d (s.mem.readSize .d (s.regs.rax+16))},rip := s.rip+3}

theorem at_inst261 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 261) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rcx) (.mem {base := some .rax, disp := 16}), 3⟩] s (inst261 s) := by
  apply wrapperAt e.geometry (size os _) 261 ⟨.mov .d (.reg .rcx) (.mem {base := some .rax, disp := 16}), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst261
  all_goals try rfl

def inst264 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := (Value.trunc .d (Value.trunc .d s.regs.rcx &&& 12))},flags := Flags.logic .d (Value.trunc .d s.regs.rcx &&& 12) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst264 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 264) :
    Path engine os.profile a.b [observe s ⟨.bin .and .d (.reg .rcx) (.imm 12), 3⟩] s (inst264 s) := by
  apply wrapperAt e.geometry (size os _) 264 ⟨.bin .and .d (.reg .rcx) (.imm 12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst264
  all_goals try rfl

def inst267 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .d (Value.trunc .d s.regs.rcx) 8 s.flags,rip := s.rip+3}

theorem at_inst267 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 267) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .d (.reg .rcx) (.imm 8), 3⟩] s (inst267 s) := by
  apply wrapperAt e.geometry (size os _) 267 ⟨.bin .cmp .d (.reg .rcx) (.imm 8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst267
  all_goals try rfl

def inst270 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+28) else {s with rip := s.rip+2}

theorem at_inst270 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 270) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 28, 2⟩] s (inst270 s) := by
  apply wrapperAt e.geometry (size os _) 270 ⟨.jcc .ne 28, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst270
  all_goals try rfl

def inst272 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rsp+16) ((s.mem.readSize .q (s.regs.rsp+16)) ||| 1),flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rsp+16)) ||| 1) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst272 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 272) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 6⟩] s (inst272 s) := by
  apply wrapperAt e.geometry (size os _) 272 ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst272
  all_goals try rfl

def inst278 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx (s.mem.readSize .q (s.regs.r12+8)) s.flags,rip := s.rip+5}

theorem at_inst278 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 278) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .r12, disp := 8}), 5⟩] s (inst278 s) := by
  apply wrapperAt e.geometry (size os _) 278 ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .r12, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst278
  all_goals try rfl

def inst283 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+15) else {s with rip := s.rip+2}

theorem at_inst283 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 283) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 15, 2⟩] s (inst283 s) := by
  apply wrapperAt e.geometry (size os _) 283 ⟨.jcc .ne 15, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst283
  all_goals try rfl

def inst285 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rsp+16) ((s.mem.readSize .q (s.regs.rsp+16)) ||| 4),flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rsp+16)) ||| 4) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst285 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 285) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 4), 6⟩] s (inst285 s) := by
  apply wrapperAt e.geometry (size os _) 285 ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 4), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst285
  all_goals try rfl

def inst291 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.mem.readSize .q (s.regs.rax+8))},rip := s.rip+4}

theorem at_inst291 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 291) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 8}), 4⟩] s (inst291 s) := by
  apply wrapperAt e.geometry (size os _) 291 ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst291
  all_goals try rfl

def inst295 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rcx,rip := s.rip+5}

theorem at_inst295 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 295) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩] s (inst295 s) := by
  apply wrapperAt e.geometry (size os _) 295 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst295
  all_goals try rfl

def inst300 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rax+16) ((s.mem.readSize .q (s.regs.rax+16)) ||| 4),flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rax+16)) ||| 4) s.undefBit.1 s.flags,rip := s.rip+5}

theorem at_inst300 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 300) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rax, disp := 16}) (.imm 4), 5⟩] s (inst300 s) := by
  apply wrapperAt e.geometry (size os _) 300 ⟨.bin .or .q (.mem {base := some .rax, disp := 16}) (.imm 4), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst300
  all_goals try rfl

def inst305 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax+24)},flags := Flags.add .q s.regs.rax 24 s.flags,rip := s.rip+4}

theorem at_inst305 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 305) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.imm 24), 4⟩] s (inst305 s) := by
  apply wrapperAt e.geometry (size os _) 305 ⟨.bin .add .q (.reg .rax) (.imm 24), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst305
  all_goals try rfl

def inst309 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.regs.rdi-1)},flags := Flags.dec .q s.regs.rdi s.flags,rip := s.rip+3}

theorem at_inst309 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 309) :
    Path engine os.profile a.b [observe s ⟨.un .dec .q (.reg .rdi), 3⟩] s (inst309 s) := by
  apply wrapperAt e.geometry (size os _) 309 ⟨.un .dec .q (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst309
  all_goals try rfl

def inst312 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+(-105))

theorem at_inst312 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 312) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-105)), 2⟩] s (inst312 s) := by
  apply wrapperAt e.geometry (size os _) 312 ⟨.jmp (.rel (-105)), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst312
  all_goals try rw [BitVec.add_comm]


end Quic.OnAck.X86_64
