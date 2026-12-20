import Proofs.QuicStreamOutX86ThroughFinish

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

def inst907 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.mem.readSize .b (s.regs.rbp+128) &&& 255) s.undefBit.1 s.flags,rip := s.rip+7}

theorem at_inst907 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 907) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.mem {base := some .rbp, disp := 128}) (.imm (-1)), 7⟩] s (inst907 s) := by
  apply wrapperAt e.geometry (size os _) 907 ⟨.bin .test .b (.mem {base := some .rbp, disp := 128}) (.imm (-1)), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst907
  all_goals try rfl

def inst914 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+95) else {s with rip := s.rip+2}

theorem at_inst914 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 914) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 95, 2⟩] s (inst914 s) := by
  apply wrapperAt e.geometry (size os _) 914 ⟨.jcc .e 95, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst914
  all_goals try rfl

def inst916 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rbp+136)},rip := s.rip+7}

theorem at_inst916 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 916) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 136}), 7⟩] s (inst916 s) := by
  apply wrapperAt e.geometry (size os _) 916 ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 136}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst916
  all_goals try rfl

def inst923 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rbp+144)},rip := s.rip+7}

theorem at_inst923 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 923) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 144}), 7⟩] s (inst923 s) := by
  apply wrapperAt e.geometry (size os _) 923 ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 144}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst923
  all_goals try rfl

def inst930 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rdx-s.regs.rdi},flags := Flags.sub .q s.regs.rdx s.regs.rdi s.flags,rip := s.rip+3}

theorem at_inst930 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 930) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rdx) (.reg .rdi), 3⟩] s (inst930 s) := by
  apply wrapperAt e.geometry (size os _) 930 ⟨.bin .sub .q (.reg .rdx) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst930
  all_goals try rfl

def inst933 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rsi := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst933 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 933) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩] s (inst933 s) := by
  apply wrapperAt e.geometry (size os _) 933 ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst933
  all_goals try rfl

def inst935 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem at_inst935 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 935) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (inst935 s) := by
  apply wrapperAt e.geometry (size os _) 935 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst935
  all_goals try rfl

def inst937 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+221)

theorem at_inst937 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 937) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 221), 5⟩] s (inst937 s) := by
  apply wrapperAt e.geometry (size os _) 937 ⟨.jmp (.rel 221), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst937
  all_goals try rfl

end Quic.StreamOut.X86_64
