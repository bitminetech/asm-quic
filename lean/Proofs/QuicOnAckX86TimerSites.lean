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

def inst821 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.regs.rbx+2200)},rip := s.rip+7}

theorem at_inst821 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 821) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rbx, disp := 2200}, 7⟩] s (inst821 s) := by
  apply wrapperAt e.geometry (size os _) 821 ⟨.lea .q .rdi {base := some .rbx, disp := 2200}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst821
  all_goals try rfl

def inst828 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.mem.readSize .q (s.regs.rbx+2192))},rip := s.rip+7}

theorem at_inst828 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 828) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 2192}), 7⟩] s (inst828 s) := by
  apply wrapperAt e.geometry (size os _) 828 ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 2192}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst828
  all_goals try rfl

def inst835 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsi+s.regs.r15)},flags := Flags.add .q s.regs.rsi s.regs.r15 s.flags,rip := s.rip+3}

theorem at_inst835 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 835) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩] s (inst835 s) := by
  apply wrapperAt e.geometry (size os _) 835 ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst835
  all_goals try rfl

def inst843 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags,rip := s.rip+5}

theorem at_inst843 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 843) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩] s (inst843 s) := by
  apply wrapperAt e.geometry (size os _) 843 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst843
  all_goals try rfl

def inst848 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+51) else {s with rip := s.rip+2}

theorem at_inst848 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 848) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 51, 2⟩] s (inst848 s) := by
  apply wrapperAt e.geometry (size os _) 848 ⟨.jcc .ne 51, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst848
  all_goals try rfl

def inst850 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rbx+72)) &&& 8) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst850 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 850) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩] s (inst850 s) := by
  apply wrapperAt e.geometry (size os _) 850 ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst850
  all_goals try rfl

def inst858 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+41) else {s with rip := s.rip+2}

theorem at_inst858 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 858) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 41, 2⟩] s (inst858 s) := by
  apply wrapperAt e.geometry (size os _) 858 ⟨.jcc .ne 41, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst858
  all_goals try rfl

def inst860 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 1},rip := s.rip+5}

theorem at_inst860 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 860) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩] s (inst860 s) := by
  apply wrapperAt e.geometry (size os _) 860 ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst860
  all_goals try rfl

def inst865 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) s.regs.rsi,rip := s.rip+5}

theorem at_inst865 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 865) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rsi), 5⟩] s (inst865 s) := by
  apply wrapperAt e.geometry (size os _) 865 ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rsi), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst865
  all_goals try rfl

def inst870 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := (s.regs.rsp+96)},rip := s.rip+5}

theorem at_inst870 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 870) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 96}, 5⟩] s (inst870 s) := by
  apply wrapperAt e.geometry (size os _) 870 ⟨.lea .q .rdi {base := some .rsp, disp := 96}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst870
  all_goals try rfl

def inst875 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.rsp+104)},rip := s.rip+5}

theorem at_inst875 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 875) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 104}, 5⟩] s (inst875 s) := by
  apply wrapperAt e.geometry (size os _) 875 ⟨.lea .q .rsi {base := some .rsp, disp := 104}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst875
  all_goals try rfl

def inst885 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rsp+104))},rip := s.rip+5}

theorem at_inst885 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 885) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 104}), 5⟩] s (inst885 s) := by
  apply wrapperAt e.geometry (size os _) 885 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 104}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst885
  all_goals try rfl

def inst890 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.regs.rbx+s.regs.rax)},rip := s.rip+4}

theorem at_inst890 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 890) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩] s (inst890 s) := by
  apply wrapperAt e.geometry (size os _) 890 ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst890
  all_goals try rfl

def inst894 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rax+16)) (-1) s.flags,rip := s.rip+5}

theorem at_inst894 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 894) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rax, disp := 16}) (.imm (-1)), 5⟩] s (inst894 s) := by
  apply wrapperAt e.geometry (size os _) 894 ⟨.bin .cmp .q (.mem {base := some .rax, disp := 16}) (.imm (-1)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst894
  all_goals try rfl

def inst899 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+11) else {s with rip := s.rip+2}

theorem at_inst899 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 899) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 11, 2⟩] s (inst899 s) := by
  apply wrapperAt e.geometry (size os _) 899 ⟨.jcc .e 11, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst899
  all_goals try rfl

def inst901 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+2296) 0,rip := s.rip+11}

theorem at_inst901 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 901) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 2296}) (.imm 0), 11⟩] s (inst901 s) := by
  apply wrapperAt e.geometry (size os _) 901 ⟨.mov .q (.mem {base := some .rbx, disp := 2296}) (.imm 0), 11⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst901
  all_goals try rfl

def inst912 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx},rip := s.rip+3}

theorem at_inst912 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 912) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩] s (inst912 s) := by
  apply wrapperAt e.geometry (size os _) 912 ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst912
  all_goals try rfl

def inst915 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := (s.regs.r15+208)},rip := s.rip+7}

theorem at_inst915 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 915) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩] s (inst915 s) := by
  apply wrapperAt e.geometry (size os _) 915 ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst915
  all_goals try rfl

def inst927 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst927 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 927) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst927 s) := by
  apply wrapperAt e.geometry (size os _) 927 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst927
  all_goals try rfl

end Quic.OnAck.X86_64
