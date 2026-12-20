import Proofs.QuicAppFramesGuard
import Proofs.QuicAppFramesX86Prepare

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

def inst68 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 64) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst68 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 68) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 64), 8⟩] s (inst68 s) := by
  apply wrapperAt e.geometry (size os _) 68 ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 64), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst68
  all_goals try rfl

def inst76 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+104) else {s with rip := s.rip+2}

theorem at_inst76 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 76) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 104, 2⟩] s (inst76 s) := by
  apply wrapperAt e.geometry (size os _) 76 ⟨.jcc .e 104, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst76
  all_goals try rfl

def inst78 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 s.regs.r13 s.flags,rip := s.rip+3}

theorem at_inst78 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 78) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩] s (inst78 s) := by
  apply wrapperAt e.geometry (size os _) 78 ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst78
  all_goals try rfl

def inst81 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+99) else {s with rip := s.rip+2}

theorem at_inst81 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 81) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 99, 2⟩] s (inst81 s) := by
  apply wrapperAt e.geometry (size os _) 81 ⟨.jcc .e 99, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst81
  all_goals try rfl

def inst182 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 16384) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst182 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 182) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 16384), 8⟩] s (inst182 s) := by
  apply wrapperAt e.geometry (size os _) 182 ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 16384), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst182
  all_goals try rfl

def inst190 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+96) else {s with rip := s.rip+2}

theorem at_inst190 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 190) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 96, 2⟩] s (inst190 s) := by
  apply wrapperAt e.geometry (size os _) 190 ⟨.jcc .e 96, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst190
  all_goals try rfl

def inst192 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13},rip := s.rip+3}

theorem at_inst192 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 192) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (inst192 s) := by
  apply wrapperAt e.geometry (size os _) 192 ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst192
  all_goals try rfl

def inst195 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r12},flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst195 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 195) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩] s (inst195 s) := by
  apply wrapperAt e.geometry (size os _) 195 ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst195
  all_goals try rfl

def inst198 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 9 s.flags,rip := s.rip+4}

theorem at_inst198 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 198) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 9), 4⟩] s (inst198 s) := by
  apply wrapperAt e.geometry (size os _) 198 ⟨.bin .cmp .q (.reg .rax) (.imm 9), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst198
  all_goals try rfl

def inst202 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+84) else {s with rip := s.rip+2}

theorem at_inst202 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 202) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 84, 2⟩] s (inst202 s) := by
  apply wrapperAt e.geometry (size os _) 202 ⟨.jcc .b 84, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst202
  all_goals try rfl

def inst288 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+224)},rip := s.rip+7}

theorem at_inst288 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 288) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 224}), 7⟩] s (inst288 s) := by
  apply wrapperAt e.geometry (size os _) 288 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 224}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst288
  all_goals try rfl

def inst295 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rax,rip := s.rip+5}

theorem at_inst295 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 295) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩] s (inst295 s) := by
  apply wrapperAt e.geometry (size os _) 295 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst295
  all_goals try rfl

def inst300 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 18446744073709551615 s.flags,rip := s.rip+4}

theorem at_inst300 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 300) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩] s (inst300 s) := by
  apply wrapperAt e.geometry (size os _) 300 ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst300
  all_goals try rfl

def inst304 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+175) else {s with rip := s.rip+6}

theorem at_inst304 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 304) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 175, 6⟩] s (inst304 s) := by
  apply wrapperAt e.geometry (size os _) 304 ⟨.jcc .e 175, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst304
  all_goals try rfl

def inst310 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13},rip := s.rip+3}

theorem at_inst310 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 310) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (inst310 s) := by
  apply wrapperAt e.geometry (size os _) 310 ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst310
  all_goals try rfl

def inst313 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r12},flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst313 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 313) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩] s (inst313 s) := by
  apply wrapperAt e.geometry (size os _) 313 ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst313
  all_goals try rfl

def inst316 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 9 s.flags,rip := s.rip+4}

theorem at_inst316 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 316) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 9), 4⟩] s (inst316 s) := by
  apply wrapperAt e.geometry (size os _) 316 ⟨.bin .cmp .q (.reg .rax) (.imm 9), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst316
  all_goals try rfl

def inst320 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+159) else {s with rip := s.rip+6}

theorem at_inst320 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 320) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 159, 6⟩] s (inst320 s) := by
  apply wrapperAt e.geometry (size os _) 320 ⟨.jcc .b 159, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst320
  all_goals try rfl

def inst485 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 128) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst485 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 485) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 128), 8⟩] s (inst485 s) := by
  apply wrapperAt e.geometry (size os _) 485 ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 128), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst485
  all_goals try rfl

def inst493 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+171) else {s with rip := s.rip+6}

theorem at_inst493 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 493) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 171, 6⟩] s (inst493 s) := by
  apply wrapperAt e.geometry (size os _) 493 ⟨.jcc .e 171, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst493
  all_goals try rfl

def inst499 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13},rip := s.rip+3}

theorem at_inst499 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 499) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (inst499 s) := by
  apply wrapperAt e.geometry (size os _) 499 ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst499
  all_goals try rfl

def inst502 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r12},flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst502 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 502) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩] s (inst502 s) := by
  apply wrapperAt e.geometry (size os _) 502 ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst502
  all_goals try rfl

def inst505 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 9 s.flags,rip := s.rip+4}

theorem at_inst505 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 505) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 9), 4⟩] s (inst505 s) := by
  apply wrapperAt e.geometry (size os _) 505 ⟨.bin .cmp .q (.reg .rax) (.imm 9), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst505
  all_goals try rfl

def inst509 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+155) else {s with rip := s.rip+6}

theorem at_inst509 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 509) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 155, 6⟩] s (inst509 s) := by
  apply wrapperAt e.geometry (size os _) 509 ⟨.jcc .b 155, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst509
  all_goals try rfl

def inst670 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 256) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst670 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 670) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 256), 8⟩] s (inst670 s) := by
  apply wrapperAt e.geometry (size os _) 670 ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 256), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst670
  all_goals try rfl

def inst678 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+171) else {s with rip := s.rip+6}

theorem at_inst678 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 678) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 171, 6⟩] s (inst678 s) := by
  apply wrapperAt e.geometry (size os _) 678 ⟨.jcc .e 171, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst678
  all_goals try rfl

def inst684 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13},rip := s.rip+3}

theorem at_inst684 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 684) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (inst684 s) := by
  apply wrapperAt e.geometry (size os _) 684 ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst684
  all_goals try rfl

def inst687 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r12},flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst687 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 687) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩] s (inst687 s) := by
  apply wrapperAt e.geometry (size os _) 687 ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst687
  all_goals try rfl

def inst690 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 9 s.flags,rip := s.rip+4}

theorem at_inst690 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 690) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 9), 4⟩] s (inst690 s) := by
  apply wrapperAt e.geometry (size os _) 690 ⟨.bin .cmp .q (.reg .rax) (.imm 9), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst690
  all_goals try rfl

def inst694 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+155) else {s with rip := s.rip+6}

theorem at_inst694 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 694) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 155, 6⟩] s (inst694 s) := by
  apply wrapperAt e.geometry (size os _) 694 ⟨.jcc .b 155, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst694
  all_goals try rfl

end Quic.AppFrames.X86_64
