import Proofs.QuicStreamTellX86LatePair

namespace Quic.StreamTell.X86_64

open X86
open Quic.Baseline Quic.StreamTell.Registered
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

def inst525 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+48)},rip := s.rip+4}

theorem at_inst525 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 525) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 48}), 4⟩] s (inst525 s) := by
  apply wrapperAt e.geometry (size os _) 525 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 48}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst525
  all_goals try rfl

def inst529 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& 24832) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst529 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 529) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.imm 24832), 6⟩] s (inst529 s) := by
  apply wrapperAt e.geometry (size os _) 529 ⟨.bin .test .q (.reg .rax) (.imm 24832), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst529
  all_goals try rfl

def inst535 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+131) else {s with rip := s.rip+6}

theorem at_inst535 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 535) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 131, 6⟩] s (inst535 s) := by
  apply wrapperAt e.geometry (size os _) 535 ⟨.jcc .ne 131, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst535
  all_goals try rfl

def inst541 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbp+328)},rip := s.rip+7}

theorem at_inst541 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 541) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 328}), 7⟩] s (inst541 s) := by
  apply wrapperAt e.geometry (size os _) 541 ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 328}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst541
  all_goals try rfl

def inst548 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rbp+312)) s.flags,rip := s.rip+7}

theorem at_inst548 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 548) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rbp, disp := 312}), 7⟩] s (inst548 s) := by
  apply wrapperAt e.geometry (size os _) 548 ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rbp, disp := 312}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst548
  all_goals try rfl

def inst555 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+115) else {s with rip := s.rip+2}

theorem at_inst555 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 555) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 115, 2⟩] s (inst555 s) := by
  apply wrapperAt e.geometry (size os _) 555 ⟨.jcc .ne 115, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst555
  all_goals try rfl

def inst672 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.mem.readSize .b (s.regs.rbp+48) &&& 8) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst672 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 672) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.mem {base := some .rbp, disp := 48}) (.imm 8), 4⟩] s (inst672 s) := by
  apply wrapperAt e.geometry (size os _) 672 ⟨.bin .test .b (.mem {base := some .rbp, disp := 48}) (.imm 8), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst672
  all_goals try rfl

def inst676 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+134) else {s with rip := s.rip+6}

theorem at_inst676 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 676) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 134, 6⟩] s (inst676 s) := by
  apply wrapperAt e.geometry (size os _) 676 ⟨.jcc .e 134, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst676
  all_goals try rfl

def inst816 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+112)},rip := s.rip+4}

theorem at_inst816 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 816) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 112}), 4⟩] s (inst816 s) := by
  apply wrapperAt e.geometry (size os _) 816 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 112}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst816
  all_goals try rfl

def inst820 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbp+344)) s.flags,rip := s.rip+7}

theorem at_inst820 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 820) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbp, disp := 344}), 7⟩] s (inst820 s) := by
  apply wrapperAt e.geometry (size os _) 820 ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbp, disp := 344}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst820
  all_goals try rfl

def inst827 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+133) else {s with rip := s.rip+6}

theorem at_inst827 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 827) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 133, 6⟩] s (inst827 s) := by
  apply wrapperAt e.geometry (size os _) 827 ⟨.jcc .e 133, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst827
  all_goals try rfl

def inst981 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+48)},rip := s.rip+4}

theorem at_inst981 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 981) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 48}), 4⟩] s (inst981 s) := by
  apply wrapperAt e.geometry (size os _) 981 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 48}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst981
  all_goals try rfl

def inst985 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& 64) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst985 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 985) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.imm 64), 6⟩] s (inst985 s) := by
  apply wrapperAt e.geometry (size os _) 985 ⟨.bin .test .q (.reg .rax) (.imm 64), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst985
  all_goals try rfl

def inst991 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+128) else {s with rip := s.rip+6}

theorem at_inst991 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 991) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 128, 6⟩] s (inst991 s) := by
  apply wrapperAt e.geometry (size os _) 991 ⟨.jcc .e 128, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst991
  all_goals try rfl

def inst997 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& 256) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst997 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 997) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.imm 256), 6⟩] s (inst997 s) := by
  apply wrapperAt e.geometry (size os _) 997 ⟨.bin .test .q (.reg .rax) (.imm 256), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst997
  all_goals try rfl

def inst1003 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+120) else {s with rip := s.rip+2}

theorem at_inst1003 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1003) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 120, 2⟩] s (inst1003 s) := by
  apply wrapperAt e.geometry (size os _) 1003 ⟨.jcc .e 120, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1003
  all_goals try rfl

def inst1005 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& 24576) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst1005 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1005) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.imm 24576), 6⟩] s (inst1005 s) := by
  apply wrapperAt e.geometry (size os _) 1005 ⟨.bin .test .q (.reg .rax) (.imm 24576), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1005
  all_goals try rfl

def inst1011 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+112) else {s with rip := s.rip+2}

theorem at_inst1011 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1011) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 112, 2⟩] s (inst1011 s) := by
  apply wrapperAt e.geometry (size os _) 1011 ⟨.jcc .e 112, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1011
  all_goals try rfl

def inst1013 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& 1544) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst1013 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1013) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.imm 1544), 6⟩] s (inst1013 s) := by
  apply wrapperAt e.geometry (size os _) 1013 ⟨.bin .test .q (.reg .rax) (.imm 1544), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1013
  all_goals try rfl

def inst1019 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+104) else {s with rip := s.rip+2}

theorem at_inst1019 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1019) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 104, 2⟩] s (inst1019 s) := by
  apply wrapperAt e.geometry (size os _) 1019 ⟨.jcc .ne 104, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1019
  all_goals try rfl

def inst1021 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& 1) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst1021 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1021) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.imm 1), 6⟩] s (inst1021 s) := by
  apply wrapperAt e.geometry (size os _) 1021 ⟨.bin .test .q (.reg .rax) (.imm 1), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1021
  all_goals try rfl

def inst1027 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+68) else {s with rip := s.rip+2}

theorem at_inst1027 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1027) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 68, 2⟩] s (inst1027 s) := by
  apply wrapperAt e.geometry (size os _) 1027 ⟨.jcc .ne 68, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1027
  all_goals try rfl

end Quic.StreamTell.X86_64
