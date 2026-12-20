import Proofs.QuicStreamOutX86Reset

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

def inst1021 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+104)},rip := s.rip+4}

theorem at_inst1021 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1021) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 104}), 4⟩] s (inst1021 s) := by
  apply wrapperAt e.geometry (size os _) 1021 ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 104}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1021
  all_goals try rfl

def inst1025 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbp+96)) s.flags,rip := s.rip+4}

theorem at_inst1025 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1025) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbp, disp := 96}), 4⟩] s (inst1025 s) := by
  apply wrapperAt e.geometry (size os _) 1025 ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbp, disp := 96}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1025
  all_goals try rfl

def inst1029 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+26) else {s with rip := s.rip+2}

theorem at_inst1029 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1029) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 26, 2⟩] s (inst1029 s) := by
  apply wrapperAt e.geometry (size os _) 1029 ⟨.jcc .b 26, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1029
  all_goals try rfl

def inst1031 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rbp+96)},rip := s.rip+4}

theorem at_inst1031 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1031) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 96}), 4⟩] s (inst1031 s) := by
  apply wrapperAt e.geometry (size os _) 1031 ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 96}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1031
  all_goals try rfl

def inst1035 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 1},rip := s.rip+5}

theorem at_inst1035 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1035) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩] s (inst1035 s) := by
  apply wrapperAt e.geometry (size os _) 1035 ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1035
  all_goals try rfl

def inst1040 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rdx := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem at_inst1040 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1040) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩] s (inst1040 s) := by
  apply wrapperAt e.geometry (size os _) 1040 ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1040
  all_goals try rfl

def inst1042 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 1},rip := s.rip+5}

theorem at_inst1042 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1042) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 1), 5⟩] s (inst1042 s) := by
  apply wrapperAt e.geometry (size os _) 1042 ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1042
  all_goals try rfl

def inst1047 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+114)

theorem at_inst1047 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1047) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 114), 2⟩] s (inst1047 s) := by
  apply wrapperAt e.geometry (size os _) 1047 ⟨.jmp (.rel 114), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1047
  all_goals try rfl

def inst1049 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbp+48) (s.mem.readSize .q (s.regs.rbp+48) &&& 18446744073709551487),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbp+48) &&& 18446744073709551487) s.undefBit.1 s.flags,rip := s.rip+8}

theorem at_inst1049 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1049) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.mem {base := some .rbp, disp := 48}) (.imm (-129)), 8⟩] s (inst1049 s) := by
  apply wrapperAt e.geometry (size os _) 1049 ⟨.bin .and .q (.mem {base := some .rbp, disp := 48}) (.imm (-129)), 8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst1049
  all_goals try rfl

end Quic.StreamOut.X86_64
