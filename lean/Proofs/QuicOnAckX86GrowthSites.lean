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

def inst741 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+88))},rip := s.rip+5}

theorem at_inst741 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 741) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}), 5⟩] s (inst741 s) := by
  apply wrapperAt e.geometry (size os _) 741 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst741
  all_goals try rfl

def inst746 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rax+s.regs.r15)},flags := Flags.add .q s.regs.rax s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst746 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 746) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩] s (inst746 s) := by
  apply wrapperAt e.geometry (size os _) 746 ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst746
  all_goals try rfl

def inst749 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) ((s.mem.readSize .q (s.regs.rsp+8))+1),flags := Flags.inc .q (s.mem.readSize .q (s.regs.rsp+8)) s.flags,rip := s.rip+5}

theorem at_inst749 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 749) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.mem {base := some .rsp, disp := 8}), 5⟩] s (inst749 s) := by
  apply wrapperAt e.geometry (size os _) 749 ⟨.un .inc .q (.mem {base := some .rsp, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst749
  all_goals try rfl

def inst754 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.mem.readSize .q (s.regs.rax+16))},rip := s.rip+4}

theorem at_inst754 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 754) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 16}), 4⟩] s (inst754 s) := by
  apply wrapperAt e.geometry (size os _) 754 ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst754
  all_goals try rfl

def inst758 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rcx &&& 134217728) s.undefBit.1 s.flags,rip := s.rip+7}

theorem at_inst758 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 758) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rcx) (.imm 134217728), 7⟩] s (inst758 s) := by
  apply wrapperAt e.geometry (size os _) 758 ⟨.bin .test .q (.reg .rcx) (.imm 134217728), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst758
  all_goals try rfl

def inst765 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+(-63)) else {s with rip := s.rip+2}

theorem at_inst765 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 765) :
    Path engine os.profile a.b [observe s ⟨.jcc .e (-63), 2⟩] s (inst765 s) := by
  apply wrapperAt e.geometry (size os _) 765 ⟨.jcc .e (-63), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst765
  all_goals try rfl

def inst767 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rax+16) ((s.mem.readSize .q (s.regs.rax+16)) &&& (-134217729)),flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rax+16)) &&& (-134217729)) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst767 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 767) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .rax, disp := 16}) (.imm (-134217729)), 8⟩] s (inst767 s) := by
  apply wrapperAt e.geometry (size os _) 767 ⟨.bin .and .q (.mem {base := some .rax, disp := 16}) (.imm (-134217729)), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst767
  all_goals try rfl

def inst775 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.mem.readSize .q (s.regs.rax+8))},rip := s.rip+4}

theorem at_inst775 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 775) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rax, disp := 8}), 4⟩] s (inst775 s) := by
  apply wrapperAt e.geometry (size os _) 775 ⟨.mov .q (.reg .rdi) (.mem {base := some .rax, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst775
  all_goals try rfl

def inst779 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (Value.trunc .w s.regs.rcx)},rip := s.rip+3}

theorem at_inst779 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 779) :
    Path engine os.profile a.b [observe s ⟨.movx .zero .d .w .rsi (.reg .rcx), 3⟩] s (inst779 s) := by
  apply wrapperAt e.geometry (size os _) 779 ⟨.movx .zero .d .w .rsi (.reg .rcx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst779
  all_goals try rfl

def inst782 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) s.regs.rdi,rip := s.rip+5}

theorem at_inst782 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 782) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdi), 5⟩] s (inst782 s) := by
  apply wrapperAt e.geometry (size os _) 782 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst782
  all_goals try rfl

def inst787 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rsi,rip := s.rip+5}

theorem at_inst787 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 787) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rsi), 5⟩] s (inst787 s) := by
  apply wrapperAt e.geometry (size os _) 787 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst787
  all_goals try rfl

def inst792 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.regs.rbx+2232)},rip := s.rip+7}

theorem at_inst792 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 792) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rbx, disp := 2232}, 7⟩] s (inst792 s) := by
  apply wrapperAt e.geometry (size os _) 792 ⟨.lea .q .rdi {base := some .rbx, disp := 2232}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst792
  all_goals try rfl

def inst799 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+40)},rip := s.rip+5}

theorem at_inst799 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 799) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (inst799 s) := by
  apply wrapperAt e.geometry (size os _) 799 ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst799
  all_goals try rfl

def inst804 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.rsp+48)},rip := s.rip+5}

theorem at_inst804 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 804) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (inst804 s) := by
  apply wrapperAt e.geometry (size os _) 804 ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst804
  all_goals try rfl

def inst809 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.regs.rsp+64)},rip := s.rip+5}

theorem at_inst809 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 809) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩] s (inst809 s) := by
  apply wrapperAt e.geometry (size os _) 809 ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst809
  all_goals try rfl

def inst819 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+(-117))

theorem at_inst819 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 819) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-117)), 2⟩] s (inst819 s) := by
  apply wrapperAt e.geometry (size os _) 819 ⟨.jmp (.rel (-117)), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst819
  all_goals try rfl

end Quic.OnAck.X86_64
