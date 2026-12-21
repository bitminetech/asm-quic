import Proofs.QuicStreamTellX86Produce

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

def inst664 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbp+48) (s.mem.readSize .q (s.regs.rbp+48) ||| 8448),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) ||| 8448) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst664 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 664) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rbp, disp := 48}) (.imm 8448), 8⟩] s (inst664 s) := by
  apply wrapperAt e.geometry (size os _) 664 ⟨.bin .or .q (.mem {base := some .rbp, disp := 48}) (.imm 8448), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst664
  all_goals try rfl

def inst789 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+56)},rip := s.rip+4}

theorem at_inst789 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 789) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 56}), 4⟩] s (inst789 s) := by
  apply wrapperAt e.geometry (size os _) 789 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 56}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst789
  all_goals try rfl

def inst793 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+24) s.regs.rax,rip := s.rip+5}

theorem at_inst793 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 793) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩] s (inst793 s) := by
  apply wrapperAt e.geometry (size os _) 793 ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst793
  all_goals try rfl

def inst798 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+48)},rip := s.rip+4}

theorem at_inst798 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 798) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 48}), 4⟩] s (inst798 s) := by
  apply wrapperAt e.geometry (size os _) 798 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 48}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst798
  all_goals try rfl

def inst802 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := s.regs.rax &&& 18446744073709551607},flags := Flags.logic .q (s.regs.rax &&& 18446744073709551607) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst802 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 802) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.reg .rax) (.imm (-9)), 4⟩] s (inst802 s) := by
  apply wrapperAt e.geometry (size os _) 802 ⟨.bin .and .q (.reg .rax) (.imm (-9)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst802
  all_goals try rfl

def inst806 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := s.regs.rax ||| 16384},flags := Flags.logic .q (s.regs.rax ||| 16384) s.undefBit.1 s.flags,rip := s.rip+6}

theorem at_inst806 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 806) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.reg .rax) (.imm 16384), 6⟩] s (inst806 s) := by
  apply wrapperAt e.geometry (size os _) 806 ⟨.bin .or .q (.reg .rax) (.imm 16384), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst806
  all_goals try rfl

def inst812 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+48) s.regs.rax,rip := s.rip+4}

theorem at_inst812 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 812) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 48}) (.reg .rax), 4⟩] s (inst812 s) := by
  apply wrapperAt e.geometry (size os _) 812 ⟨.mov .q (.mem {base := some .rbp, disp := 48}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst812
  all_goals try rfl

def inst940 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+112)},rip := s.rip+4}

theorem at_inst940 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 940) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 112}), 4⟩] s (inst940 s) := by
  apply wrapperAt e.geometry (size os _) 940 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 112}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst940
  all_goals try rfl

def inst944 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rax},rip := s.rip+3}

theorem at_inst944 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 944) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩] s (inst944 s) := by
  apply wrapperAt e.geometry (size os _) 944 ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst944
  all_goals try rfl

def inst947 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.mem.readSize .q (s.regs.rbp+344)},flags := Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rbp+344)) s.flags,rip := s.rip+7}

theorem at_inst947 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 947) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rbp, disp := 344}), 7⟩] s (inst947 s) := by
  apply wrapperAt e.geometry (size os _) 947 ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rbp, disp := 344}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst947
  all_goals try rfl

def inst954 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+24) s.regs.rcx,rip := s.rip+5}

theorem at_inst954 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 954) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rcx), 5⟩] s (inst954 s) := by
  apply wrapperAt e.geometry (size os _) 954 ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst954
  all_goals try rfl

def inst959 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+344) s.regs.rax,rip := s.rip+7}

theorem at_inst959 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 959) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 344}) (.reg .rax), 7⟩] s (inst959 s) := by
  apply wrapperAt e.geometry (size os _) 959 ⟨.mov .q (.mem {base := some .rbp, disp := 344}) (.reg .rax), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst959
  all_goals try rfl

end Quic.StreamTell.X86_64
