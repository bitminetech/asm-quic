import Proofs.QuicStreamOutX86Prime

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

def inst118 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 512) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst118 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 118) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 512), 8⟩] s (inst118 s) := by
  apply wrapperAt e.geometry (size os _) 118 ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 512), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst118
  all_goals try rfl

def inst126 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+272) else {s with rip := s.rip+6}

theorem at_inst126 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 126) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 272, 6⟩] s (inst126 s) := by
  apply wrapperAt e.geometry (size os _) 126 ⟨.jcc .e 272, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst126
  all_goals try rfl

def inst132 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13},rip := s.rip+3}

theorem at_inst132 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 132) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (inst132 s) := by
  apply wrapperAt e.geometry (size os _) 132 ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst132
  all_goals try rfl

def inst135 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r12},flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst135 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 135) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩] s (inst135 s) := by
  apply wrapperAt e.geometry (size os _) 135 ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst135
  all_goals try rfl

def inst138 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 25 s.flags,rip := s.rip+4}

theorem at_inst138 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 138) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 25), 4⟩] s (inst138 s) := by
  apply wrapperAt e.geometry (size os _) 138 ⟨.bin .cmp .q (.reg .rax) (.imm 25), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst138
  all_goals try rfl

def inst142 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+256) else {s with rip := s.rip+6}

theorem at_inst142 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 142) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 256, 6⟩] s (inst142 s) := by
  apply wrapperAt e.geometry (size os _) 142 ⟨.jcc .b 256, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst142
  all_goals try rfl

def inst404 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 1024) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst404 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 404) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 1024), 8⟩] s (inst404 s) := by
  apply wrapperAt e.geometry (size os _) 404 ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 1024), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst404
  all_goals try rfl

def inst412 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+222) else {s with rip := s.rip+6}

theorem at_inst412 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 412) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 222, 6⟩] s (inst412 s) := by
  apply wrapperAt e.geometry (size os _) 412 ⟨.jcc .e 222, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst412
  all_goals try rfl

def inst418 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13},rip := s.rip+3}

theorem at_inst418 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 418) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (inst418 s) := by
  apply wrapperAt e.geometry (size os _) 418 ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst418
  all_goals try rfl

def inst421 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r12},flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst421 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 421) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩] s (inst421 s) := by
  apply wrapperAt e.geometry (size os _) 421 ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst421
  all_goals try rfl

def inst424 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 17 s.flags,rip := s.rip+4}

theorem at_inst424 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 424) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 17), 4⟩] s (inst424 s) := by
  apply wrapperAt e.geometry (size os _) 424 ⟨.bin .cmp .q (.reg .rax) (.imm 17), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst424
  all_goals try rfl

def inst428 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+206) else {s with rip := s.rip+6}

theorem at_inst428 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 428) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 206, 6⟩] s (inst428 s) := by
  apply wrapperAt e.geometry (size os _) 428 ⟨.jcc .b 206, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst428
  all_goals try rfl

def inst640 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+48)},rip := s.rip+4}

theorem at_inst640 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 640) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 48}), 4⟩] s (inst640 s) := by
  apply wrapperAt e.geometry (size os _) 640 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 48}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst640
  all_goals try rfl

def inst644 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& 4096) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst644 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 644) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.imm 4096), 6⟩] s (inst644 s) := by
  apply wrapperAt e.geometry (size os _) 644 ⟨.bin .test .q (.reg .rax) (.imm 4096), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst644
  all_goals try rfl

def inst650 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+237) else {s with rip := s.rip+6}

theorem at_inst650 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 650) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 237, 6⟩] s (inst650 s) := by
  apply wrapperAt e.geometry (size os _) 650 ⟨.jcc .e 237, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst650
  all_goals try rfl

def inst656 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& 256) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst656 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 656) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.imm 256), 6⟩] s (inst656 s) := by
  apply wrapperAt e.geometry (size os _) 656 ⟨.bin .test .q (.reg .rax) (.imm 256), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst656
  all_goals try rfl

def inst662 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+217) else {s with rip := s.rip+6}

theorem at_inst662 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 662) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 217, 6⟩] s (inst662 s) := by
  apply wrapperAt e.geometry (size os _) 662 ⟨.jcc .ne 217, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst662
  all_goals try rfl

def inst668 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13},rip := s.rip+3}

theorem at_inst668 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 668) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩] s (inst668 s) := by
  apply wrapperAt e.geometry (size os _) 668 ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst668
  all_goals try rfl

def inst671 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.r12},flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags,rip := s.rip+3}

theorem at_inst671 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 671) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩] s (inst671 s) := by
  apply wrapperAt e.geometry (size os _) 671 ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst671
  all_goals try rfl

def inst674 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 17 s.flags,rip := s.rip+4}

theorem at_inst674 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 674) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 17), 4⟩] s (inst674 s) := by
  apply wrapperAt e.geometry (size os _) 674 ⟨.bin .cmp .q (.reg .rax) (.imm 17), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst674
  all_goals try rfl

def inst678 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+209) else {s with rip := s.rip+6}

theorem at_inst678 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 678) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 209, 6⟩] s (inst678 s) := by
  apply wrapperAt e.geometry (size os _) 678 ⟨.jcc .b 209, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst678
  all_goals try rfl

end Quic.StreamOut.X86_64
