import Proofs.QuicConnTellX86Epilogue

namespace Quic.ConnTell.X86_64

open X86
open Quic.Baseline Quic.ConnTell.Registered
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

def inst640 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rbx+24))},rip := s.rip+4}

theorem at_inst640 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 640) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 24}), 4⟩] s (inst640 s) := by
  apply wrapperAt e.geometry (size os _) 640 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 24}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst640
  all_goals try rfl

def inst644 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+24) s.regs.rax,rip := s.rip+4}

theorem at_inst644 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 644) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.reg .rax), 4⟩] s (inst644 s) := by
  apply wrapperAt e.geometry (size os _) 644 ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst644
  all_goals try rfl

def inst648 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rbx+88))},rip := s.rip+4}

theorem at_inst648 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 648) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 88}), 4⟩] s (inst648 s) := by
  apply wrapperAt e.geometry (size os _) 648 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 88}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst648
  all_goals try rfl

def inst652 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+32) s.regs.rax,rip := s.rip+4}

theorem at_inst652 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 652) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 32}) (.reg .rax), 4⟩] s (inst652 s) := by
  apply wrapperAt e.geometry (size os _) 652 ⟨.mov .q (.mem {base := some .rbp, disp := 32}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst652
  all_goals try rfl

def inst656 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rbx+80))},rip := s.rip+4}

theorem at_inst656 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 656) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 80}), 4⟩] s (inst656 s) := by
  apply wrapperAt e.geometry (size os _) 656 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 80}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst656
  all_goals try rfl

def inst660 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+40) s.regs.rax,rip := s.rip+4}

theorem at_inst660 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 660) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 40}) (.reg .rax), 4⟩] s (inst660 s) := by
  apply wrapperAt e.geometry (size os _) 660 ⟨.mov .q (.mem {base := some .rbp, disp := 40}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst660
  all_goals try rfl

def inst664 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbx+72) ((s.mem.readSize .q (s.regs.rbx+72)) &&& (-5)),flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rbx+72)) &&& (-5)) s.undefBit.1 s.flags,rip := s.rip+5}

theorem at_inst664 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 664) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-5)), 5⟩] s (inst664 s) := by
  apply wrapperAt e.geometry (size os _) 664 ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-5)), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst664
  all_goals try rfl

def inst669 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst669 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 669) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst669 s) := by
  apply wrapperAt e.geometry (size os _) 669 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst669
  all_goals try rfl

end Quic.ConnTell.X86_64
