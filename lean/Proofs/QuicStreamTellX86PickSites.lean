import Proofs.QuicStreamTellX86PublishStream
import Proofs.QuicStreamTellX86Tag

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

def inst144 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst144 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 144) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst144 s) := by
  apply wrapperAt e.geometry (size os _) 144 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst144
  all_goals try rfl

def inst147 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+972) else {s with rip := s.rip+6}

theorem at_inst147 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 147) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 972, 6⟩] s (inst147 s) := by
  apply wrapperAt e.geometry (size os _) 147 ⟨.jcc .ne 972, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst147
  all_goals try rfl

def inst153 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+80)},rip := s.rip+5}

theorem at_inst153 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 153) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩] s (inst153 s) := by
  apply wrapperAt e.geometry (size os _) 153 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst153
  all_goals try rfl

def inst158 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.r14},flags := Flags.add .q s.regs.rax s.regs.r14 s.flags,rip := s.rip+3}

theorem at_inst158 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 158) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩] s (inst158 s) := by
  apply wrapperAt e.geometry (size os _) 158 ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst158
  all_goals try rfl

def inst161 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rax},rip := s.rip+3}

theorem at_inst161 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 161) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩] s (inst161 s) := by
  apply wrapperAt e.geometry (size os _) 161 ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst161
  all_goals try rfl

def inst356 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst356 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 356) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst356 s) := by
  apply wrapperAt e.geometry (size os _) 356 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst356
  all_goals try rfl

def inst359 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+760) else {s with rip := s.rip+6}

theorem at_inst359 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 359) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 760, 6⟩] s (inst359 s) := by
  apply wrapperAt e.geometry (size os _) 359 ⟨.jcc .ne 760, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst359
  all_goals try rfl

def inst365 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+80)},rip := s.rip+5}

theorem at_inst365 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 365) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩] s (inst365 s) := by
  apply wrapperAt e.geometry (size os _) 365 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst365
  all_goals try rfl

def inst370 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.r14},flags := Flags.add .q s.regs.rax s.regs.r14 s.flags,rip := s.rip+3}

theorem at_inst370 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 370) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩] s (inst370 s) := by
  apply wrapperAt e.geometry (size os _) 370 ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst370
  all_goals try rfl

def inst373 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) s.regs.rax,rip := s.rip+5}

theorem at_inst373 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 373) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩] s (inst373 s) := by
  apply wrapperAt e.geometry (size os _) 373 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst373
  all_goals try rfl

def inst628 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst628 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 628) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst628 s) := by
  apply wrapperAt e.geometry (size os _) 628 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst628
  all_goals try rfl

def inst631 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+488) else {s with rip := s.rip+6}

theorem at_inst631 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 631) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 488, 6⟩] s (inst631 s) := by
  apply wrapperAt e.geometry (size os _) 631 ⟨.jcc .ne 488, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst631
  all_goals try rfl

def inst637 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+80)},rip := s.rip+5}

theorem at_inst637 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 637) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩] s (inst637 s) := by
  apply wrapperAt e.geometry (size os _) 637 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst637
  all_goals try rfl

def inst642 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.r14},flags := Flags.add .q s.regs.rax s.regs.r14 s.flags,rip := s.rip+3}

theorem at_inst642 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 642) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩] s (inst642 s) := by
  apply wrapperAt e.geometry (size os _) 642 ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst642
  all_goals try rfl

def inst645 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rax},rip := s.rip+3}

theorem at_inst645 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 645) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩] s (inst645 s) := by
  apply wrapperAt e.geometry (size os _) 645 ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst645
  all_goals try rfl

def inst753 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst753 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 753) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst753 s) := by
  apply wrapperAt e.geometry (size os _) 753 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst753
  all_goals try rfl

def inst756 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+363) else {s with rip := s.rip+6}

theorem at_inst756 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 756) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 363, 6⟩] s (inst756 s) := by
  apply wrapperAt e.geometry (size os _) 756 ⟨.jcc .ne 363, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst756
  all_goals try rfl

def inst762 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+80)},rip := s.rip+5}

theorem at_inst762 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 762) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩] s (inst762 s) := by
  apply wrapperAt e.geometry (size os _) 762 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst762
  all_goals try rfl

def inst767 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.r14},flags := Flags.add .q s.regs.rax s.regs.r14 s.flags,rip := s.rip+3}

theorem at_inst767 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 767) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩] s (inst767 s) := by
  apply wrapperAt e.geometry (size os _) 767 ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst767
  all_goals try rfl

def inst770 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rax},rip := s.rip+3}

theorem at_inst770 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 770) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩] s (inst770 s) := by
  apply wrapperAt e.geometry (size os _) 770 ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst770
  all_goals try rfl

def inst904 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst904 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 904) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst904 s) := by
  apply wrapperAt e.geometry (size os _) 904 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst904
  all_goals try rfl

def inst907 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+212) else {s with rip := s.rip+6}

theorem at_inst907 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 907) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 212, 6⟩] s (inst907 s) := by
  apply wrapperAt e.geometry (size os _) 907 ⟨.jcc .ne 212, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst907
  all_goals try rfl

def inst913 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+80)},rip := s.rip+5}

theorem at_inst913 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 913) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩] s (inst913 s) := by
  apply wrapperAt e.geometry (size os _) 913 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst913
  all_goals try rfl

def inst918 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.regs.r14},flags := Flags.add .q s.regs.rax s.regs.r14 s.flags,rip := s.rip+3}

theorem at_inst918 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 918) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩] s (inst918 s) := by
  apply wrapperAt e.geometry (size os _) 918 ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst918
  all_goals try rfl

def inst921 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rax},rip := s.rip+3}

theorem at_inst921 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 921) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩] s (inst921 s) := by
  apply wrapperAt e.geometry (size os _) 921 ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst921
  all_goals try rfl

end Quic.StreamTell.X86_64
