import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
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

def inst216 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp},rip := s.rip+3}

theorem at_inst216 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 216) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩] s (inst216 s) := by
  apply wrapperAt e.geometry (size os _) 216 ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst216
  all_goals try rfl

def inst219 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12},rip := s.rip+3}

theorem at_inst219 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 219) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩] s (inst219 s) := by
  apply wrapperAt e.geometry (size os _) 219 ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst219
  all_goals try rfl

def inst222 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdi s.regs.rsi s.flags,rip := s.rip+3}

theorem at_inst222 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 222) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩] s (inst222 s) := by
  apply wrapperAt e.geometry (size os _) 222 ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst222
  all_goals try rfl

def inst225 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+2+103) else {s with rip := s.rip+2}

theorem at_inst225 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 225) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 103, 2⟩] s (inst225 s) := by
  apply wrapperAt e.geometry (size os _) 225 ⟨.jcc .ae 103, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst225
  all_goals try rfl

def inst227 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rdi,rip := s.rip+5}

theorem at_inst227 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 227) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩] s (inst227 s) := by
  apply wrapperAt e.geometry (size os _) 227 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst227
  all_goals try rfl

def inst232 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rsi,rip := s.rip+5}

theorem at_inst232 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 232) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩] s (inst232 s) := by
  apply wrapperAt e.geometry (size os _) 232 ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst232
  all_goals try rfl

def inst237 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsi},rip := s.rip+3}

theorem at_inst237 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 237) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩] s (inst237 s) := by
  apply wrapperAt e.geometry (size os _) 237 ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst237
  all_goals try rfl

def inst240 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := (s.regs.r8-s.regs.rdi)},flags := Flags.sub .q s.regs.r8 s.regs.rdi s.flags,rip := s.rip+3}

theorem at_inst240 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 240) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .r8) (.reg .rdi), 3⟩] s (inst240 s) := by
  apply wrapperAt e.geometry (size os _) 240 ⟨.bin .sub .q (.reg .r8) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst240
  all_goals try rfl

def inst243 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 8},rip := s.rip+5}

theorem at_inst243 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 243) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩] s (inst243 s) := by
  apply wrapperAt e.geometry (size os _) 243 ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst243
  all_goals try rfl

def inst248 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 s.regs.rcx s.flags,rip := s.rip+3}

theorem at_inst248 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 248) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩] s (inst248 s) := by
  apply wrapperAt e.geometry (size os _) 248 ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst248
  all_goals try rfl

def inst251 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := if Cc.a.eval s.flags then s.regs.rcx else s.regs.r8},rip := s.rip+4}

theorem at_inst251 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 251) :
    Path engine os.profile a.b [observe s ⟨.cmov .a .q .r8 (.reg .rcx), 4⟩] s (inst251 s) := by
  apply wrapperAt e.geometry (size os _) 251 ⟨.cmov .a .q .r8 (.reg .rcx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst251
  all_goals try rfl

def inst255 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.r8,rip := s.rip+5}

theorem at_inst255 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 255) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r8), 5⟩] s (inst255 s) := by
  apply wrapperAt e.geometry (size os _) 255 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r8), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst255
  all_goals try rfl

def inst260 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r9 := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst260 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 260) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩] s (inst260 s) := by
  apply wrapperAt e.geometry (size os _) 260 ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst260
  all_goals try rfl

def inst263 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .b s.regs.rax (s.mem.readSize .b (s.regs.rdi+s.regs.r9))},rip := s.rip+4}

theorem at_inst263 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 263) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.reg .rax) (.mem {base := some .rdi, index := some .r9}), 4⟩] s (inst263 s) := by
  apply wrapperAt e.geometry (size os _) 263 ⟨.mov .b (.reg .rax) (.mem {base := some .rdi, index := some .r9}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst263
  all_goals try rfl

def inst267 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+s.regs.r9+32) (Value.trunc .b s.regs.rax),rip := s.rip+5}

theorem at_inst267 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 267) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rsp, index := some .r9, disp := 32}) (.reg .rax), 5⟩] s (inst267 s) := by
  apply wrapperAt e.geometry (size os _) 267 ⟨.mov .b (.mem {base := some .rsp, index := some .r9, disp := 32}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst267
  all_goals try rfl

def inst272 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := (s.regs.r9+1)},flags := Flags.inc .q s.regs.r9 s.flags,rip := s.rip+3}

theorem at_inst272 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 272) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r9), 3⟩] s (inst272 s) := by
  apply wrapperAt e.geometry (size os _) 272 ⟨.un .inc .q (.reg .r9), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst272
  all_goals try rfl

def inst275 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r9 s.regs.r8 s.flags,rip := s.rip+3}

theorem at_inst275 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 275) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩] s (inst275 s) := by
  apply wrapperAt e.geometry (size os _) 275 ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst275
  all_goals try rfl

def inst278 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+(-17)) else {s with rip := s.rip+2}

theorem at_inst278 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 278) :
    Path engine os.profile a.b [observe s ⟨.jcc .b (-17), 2⟩] s (inst278 s) := by
  apply wrapperAt e.geometry (size os _) 278 ⟨.jcc .b (-17), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst278
  all_goals try rfl

def inst280 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.regs.rsp+32)},rip := s.rip+5}

theorem at_inst280 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 280) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩] s (inst280 s) := by
  apply wrapperAt e.geometry (size os _) 280 ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst280
  all_goals try rfl

def inst285 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+40)},rip := s.rip+5}

theorem at_inst285 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 285) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (inst285 s) := by
  apply wrapperAt e.geometry (size os _) 285 ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst285
  all_goals try rfl

def inst290 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+48)},rip := s.rip+5}

theorem at_inst290 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 290) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (inst290 s) := by
  apply wrapperAt e.geometry (size os _) 290 ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst290
  all_goals try rfl

def inst300 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.mem.readSize .q (s.regs.rsp+64))},rip := s.rip+5}

theorem at_inst300 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 300) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩] s (inst300 s) := by
  apply wrapperAt e.geometry (size os _) 300 ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst300
  all_goals try rfl

def inst305 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.mem.readSize .q (s.regs.rsp+72))},rip := s.rip+5}

theorem at_inst305 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 305) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 72}), 5⟩] s (inst305 s) := by
  apply wrapperAt e.geometry (size os _) 305 ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 72}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst305
  all_goals try rfl

def inst310 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst310 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 310) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst310 s) := by
  apply wrapperAt e.geometry (size os _) 310 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst310
  all_goals try rfl

def inst313 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+15) else {s with rip := s.rip+2}

theorem at_inst313 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 313) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 15, 2⟩] s (inst313 s) := by
  apply wrapperAt e.geometry (size os _) 313 ⟨.jcc .ne 15, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst313
  all_goals try rfl

def inst315 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+48))},rip := s.rip+5}

theorem at_inst315 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 315) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩] s (inst315 s) := by
  apply wrapperAt e.geometry (size os _) 315 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst315
  all_goals try rfl

def inst320 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax+s.regs.rdi)},flags := Flags.add .q s.regs.rax s.regs.rdi s.flags,rip := s.rip+3}

theorem at_inst320 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 320) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩] s (inst320 s) := by
  apply wrapperAt e.geometry (size os _) 320 ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst320
  all_goals try rfl

def inst323 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.mem.readSize .q (s.regs.rsp+56))},rip := s.rip+5}

theorem at_inst323 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 323) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 56}), 5⟩] s (inst323 s) := by
  apply wrapperAt e.geometry (size os _) 323 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 56}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst323
  all_goals try rfl

def inst328 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+4)

theorem at_inst328 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 328) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 4), 2⟩] s (inst328 s) := by
  apply wrapperAt e.geometry (size os _) 328 ⟨.jmp (.rel 4), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst328
  all_goals try rfl

def inst330 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst330 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 330) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst330 s) := by
  apply wrapperAt e.geometry (size os _) 330 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst330
  all_goals try rfl

def inst332 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rdx := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst332 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 332) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩] s (inst332 s) := by
  apply wrapperAt e.geometry (size os _) 332 ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst332
  all_goals try rfl

def inst334 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst334 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 334) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst334 s) := by
  apply wrapperAt e.geometry (size os _) 334 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst334
  all_goals try rfl

def inst337 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+404) else {s with rip := s.rip+6}

theorem at_inst337 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 337) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 404, 6⟩] s (inst337 s) := by
  apply wrapperAt e.geometry (size os _) 337 ⟨.jcc .e 404, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst337
  all_goals try rfl

def inst343 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rax},rip := s.rip+3}

theorem at_inst343 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 343) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩] s (inst343 s) := by
  apply wrapperAt e.geometry (size os _) 343 ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst343
  all_goals try rfl

def inst346 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.mem.readSize .q (s.regs.r14+64))},rip := s.rip+4}

theorem at_inst346 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 346) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r14, disp := 64}), 4⟩] s (inst346 s) := by
  apply wrapperAt e.geometry (size os _) 346 ⟨.mov .q (.reg .rcx) (.mem {base := some .r14, disp := 64}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst346
  all_goals try rfl

def inst350 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst350 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 350) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩] s (inst350 s) := by
  apply wrapperAt e.geometry (size os _) 350 ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst350
  all_goals try rfl

def inst353 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+363) else {s with rip := s.rip+6}

theorem at_inst353 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 353) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 363, 6⟩] s (inst353 s) := by
  apply wrapperAt e.geometry (size os _) 353 ⟨.jcc .b 363, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst353
  all_goals try rfl

def inst359 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rcx},rip := s.rip+3}

theorem at_inst359 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 359) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩] s (inst359 s) := by
  apply wrapperAt e.geometry (size os _) 359 ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst359
  all_goals try rfl

def inst362 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := (s.regs.r8-s.regs.rdx)},flags := Flags.sub .q s.regs.r8 s.regs.rdx s.flags,rip := s.rip+3}

theorem at_inst362 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 362) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .r8) (.reg .rdx), 3⟩] s (inst362 s) := by
  apply wrapperAt e.geometry (size os _) 362 ⟨.bin .sub .q (.reg .r8) (.reg .rdx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst362
  all_goals try rfl

def inst365 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.r8,rip := s.rip+5}

theorem at_inst365 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 365) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r8), 5⟩] s (inst365 s) := by
  apply wrapperAt e.geometry (size os _) 365 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r8), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst365
  all_goals try rfl

def inst370 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q s.regs.rsp)},rip := s.rip+4}

theorem at_inst370 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 370) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩] s (inst370 s) := by
  apply wrapperAt e.geometry (size os _) 370 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst370
  all_goals try rfl

def inst374 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rax s.regs.r8,rip := s.rip+3}

theorem at_inst374 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 374) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rax}) (.reg .r8), 3⟩] s (inst374 s) := by
  apply wrapperAt e.geometry (size os _) 374 ⟨.mov .q (.mem {base := some .rax}) (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst374
  all_goals try rfl

def inst377 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+8) s.regs.rcx,rip := s.rip+4}

theorem at_inst377 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 377) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rcx), 4⟩] s (inst377 s) := by
  apply wrapperAt e.geometry (size os _) 377 ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rcx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst377
  all_goals try rfl

def inst381 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) 1,rip := s.rip+9}

theorem at_inst381 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 381) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 1), 9⟩] s (inst381 s) := by
  apply wrapperAt e.geometry (size os _) 381 ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 1), 9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst381
  all_goals try rfl

end Quic.FrameAck.X86_64
