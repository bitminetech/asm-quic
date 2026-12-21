import Proofs.QuicV3X86_64Width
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

def inst99 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst99 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 99) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst99 s) := by
  apply wrapperAt e.geometry (size os _) 99 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst99
  all_goals try rfl

def inst102 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+639) else {s with rip := s.rip+6}

theorem at_inst102 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 102) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 639, 6⟩] s (inst102 s) := by
  apply wrapperAt e.geometry (size os _) 102 ⟨.jcc .ne 639, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst102
  all_goals try rfl

def inst108 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := (s.mem.readSize .q (s.regs.rsp+152))},rip := s.rip+8}

theorem at_inst108 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 108) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rbp) (.mem {base := some .rsp, disp := 152}), 8⟩] s (inst108 s) := by
  apply wrapperAt e.geometry (size os _) 108 ⟨.mov .q (.reg .rbp) (.mem {base := some .rsp, disp := 152}), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst108
  all_goals try rfl

def inst116 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := (s.regs.rbp+(s.mem.readSize .q (s.regs.r14+88)))},flags := Flags.add .q s.regs.rbp (s.mem.readSize .q (s.regs.r14+88)) s.flags,rip := s.rip+4}

theorem at_inst116 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 116) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rbp) (.mem {base := some .r14, disp := 88}), 4⟩] s (inst116 s) := by
  apply wrapperAt e.geometry (size os _) 116 ⟨.bin .add .q (.reg .rbp) (.mem {base := some .r14, disp := 88}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst116
  all_goals try rfl

def inst120 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13},rip := s.rip+3}

theorem at_inst120 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 120) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩] s (inst120 s) := by
  apply wrapperAt e.geometry (size os _) 120 ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst120
  all_goals try rfl

def inst123 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) s.regs.rsi,rip := s.rip+5}

theorem at_inst123 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 123) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rsi), 5⟩] s (inst123 s) := by
  apply wrapperAt e.geometry (size os _) 123 ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst123
  all_goals try rfl

def inst128 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.regs.rsp+96)},rip := s.rip+5}

theorem at_inst128 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 128) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 96}, 5⟩] s (inst128 s) := by
  apply wrapperAt e.geometry (size os _) 128 ⟨.lea .q .rdi {base := some .rsp, disp := 96}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst128
  all_goals try rfl

def inst133 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+104)},rip := s.rip+5}

theorem at_inst133 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 133) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 104}, 5⟩] s (inst133 s) := by
  apply wrapperAt e.geometry (size os _) 133 ⟨.lea .q .rsi {base := some .rsp, disp := 104}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst133
  all_goals try rfl

def inst143 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+104))},rip := s.rip+5}

theorem at_inst143 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 143) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 104}), 5⟩] s (inst143 s) := by
  apply wrapperAt e.geometry (size os _) 143 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 104}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst143
  all_goals try rfl

def inst148 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rbx+s.regs.rax)},rip := s.rip+4}

theorem at_inst148 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 148) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩] s (inst148 s) := by
  apply wrapperAt e.geometry (size os _) 148 ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst148
  all_goals try rfl

def inst152 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.mem.readSize .q (s.regs.r14+64))},rip := s.rip+4}

theorem at_inst152 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 152) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r14, disp := 64}), 4⟩] s (inst152 s) := by
  apply wrapperAt e.geometry (size os _) 152 ⟨.mov .q (.reg .rcx) (.mem {base := some .r14, disp := 64}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst152
  all_goals try rfl

def inst156 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rax+8)) s.flags,rip := s.rip+4}

theorem at_inst156 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 156) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rax, disp := 8}), 4⟩] s (inst156 s) := by
  apply wrapperAt e.geometry (size os _) 156 ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rax, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst156
  all_goals try rfl

def inst160 (s : Cpu) : Cpu :=
  if Cc.ae.eval s.flags then s.setRipChecked (s.rip+6+563) else {s with rip := s.rip+6}

theorem at_inst160 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 160) :
    Path engine os.profile a.b [observe s ⟨.jcc .ae 563, 6⟩] s (inst160 s) := by
  apply wrapperAt e.geometry (size os _) 160 ⟨.jcc .ae 563, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst160
  all_goals try rfl

def inst166 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.r14+80))},rip := s.rip+4}

theorem at_inst166 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 166) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 80}), 4⟩] s (inst166 s) := by
  apply wrapperAt e.geometry (size os _) 166 ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 80}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst166
  all_goals try rfl

def inst170 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rax,rip := s.rip+5}

theorem at_inst170 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 170) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩] s (inst170 s) := by
  apply wrapperAt e.geometry (size os _) 170 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst170
  all_goals try rfl

def inst175 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.r14+72))},rip := s.rip+4}

theorem at_inst175 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 175) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 72}), 4⟩] s (inst175 s) := by
  apply wrapperAt e.geometry (size os _) 175 ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 72}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst175
  all_goals try rfl

def inst179 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.mem.readSize .q (s.regs.rbx+2088))},rip := s.rip+7}

theorem at_inst179 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 179) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 2088}), 7⟩] s (inst179 s) := by
  apply wrapperAt e.geometry (size os _) 179 ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 2088}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst179
  all_goals try rfl

def inst186 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rax},rip := s.rip+3}

theorem at_inst186 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 186) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩] s (inst186 s) := by
  apply wrapperAt e.geometry (size os _) 186 ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst186
  all_goals try rfl

def inst189 (s : Cpu) : Cpu :=
  Quic.V3.X86_64.shifted s .shl .q .rax (Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8)) 3

theorem at_inst189 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 189) :
    Path engine os.profile a.b [observe s ⟨.shift .shl .q (.reg .rax) .cl, 3⟩] s (inst189 s) := by
  apply wrapperAt e.geometry (size os _) 189 ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  exact Quic.V3.X86_64.shiftStep s live .shl .q .rax .cl 3

def inst192 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.rax},rip := s.rip+3}

theorem at_inst192 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 192) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩] s (inst192 s) := by
  apply wrapperAt e.geometry (size os _) 192 ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst192
  all_goals try rfl

def inst195 (s : Cpu) : Cpu :=
  Quic.V3.X86_64.shifted s .shr .q .r9 (Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8)) 3

theorem at_inst195 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 195) :
    Path engine os.profile a.b [observe s ⟨.shift .shr .q (.reg .r9) .cl, 3⟩] s (inst195 s) := by
  apply wrapperAt e.geometry (size os _) 195 ⟨.shift .shr .q (.reg .r9) .cl, 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  exact Quic.V3.X86_64.shiftStep s live .shr .q .r9 .cl 3

def inst198 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r9 s.regs.r8 s.flags,rip := s.rip+3}

theorem at_inst198 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 198) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩] s (inst198 s) := by
  apply wrapperAt e.geometry (size os _) 198 ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst198
  all_goals try rfl

def inst201 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := (-1)},rip := s.rip+7}

theorem at_inst201 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 201) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r9) (.imm (-1)), 7⟩] s (inst201 s) := by
  apply wrapperAt e.geometry (size os _) 201 ⟨.mov .q (.reg .r9) (.imm (-1)), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst201
  all_goals try rfl

def inst208 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := if Cc.ne.eval s.flags then s.regs.r9 else s.regs.rax},rip := s.rip+4}

theorem at_inst208 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 208) :
    Path engine os.profile a.b [observe s ⟨.cmov .ne .q .rax (.reg .r9), 4⟩] s (inst208 s) := by
  apply wrapperAt e.geometry (size os _) 208 ⟨.cmov .ne .q .rax (.reg .r9), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst208
  all_goals try rfl

def inst212 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r14+88) s.regs.rax,rip := s.rip+4}

theorem at_inst212 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 212) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r14, disp := 88}) (.reg .rax), 4⟩] s (inst212 s) := by
  apply wrapperAt e.geometry (size os _) 212 ⟨.mov .q (.mem {base := some .r14, disp := 88}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst212
  all_goals try rfl

end Quic.FrameAck.X86_64
