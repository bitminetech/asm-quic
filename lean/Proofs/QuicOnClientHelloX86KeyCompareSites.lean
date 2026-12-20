import Proofs.QuicOnClientHelloX86KeyLoad

namespace Quic.OnClientHello.X86_64

open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

def inst2041 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 29 s.flags,rip := s.rip+4}

theorem at_inst2041 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2041) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.imm 29), 4⟩] s (inst2041 s) := by
  apply wrapperAt e.geometry (size os _) 2041 ⟨.bin .cmp .q (.reg .r8) (.imm 29), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2041
  all_goals try rfl

def inst2045 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+22) else {s with rip := s.rip+2}

theorem at_inst2045 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2045) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 22, 2⟩] s (inst2045 s) := by
  apply wrapperAt e.geometry (size os _) 2045 ⟨.jcc .ne 22, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2045
  all_goals try rfl

def inst2047 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 32 s.flags,rip := s.rip+4}

theorem at_inst2047 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2047) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 32), 4⟩] s (inst2047 s) := by
  apply wrapperAt e.geometry (size os _) 2047 ⟨.bin .cmp .q (.reg .rdx) (.imm 32), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2047
  all_goals try rfl

def inst2051 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+50) else {s with rip := s.rip+2}

theorem at_inst2051 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2051) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 50, 2⟩] s (inst2051 s) := by
  apply wrapperAt e.geometry (size os _) 2051 ⟨.jcc .ne 50, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2051
  all_goals try rfl

def inst2069 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 23 s.flags,rip := s.rip+4}

theorem at_inst2069 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2069) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.imm 23), 4⟩] s (inst2069 s) := by
  apply wrapperAt e.geometry (size os _) 2069 ⟨.bin .cmp .q (.reg .r8) (.imm 23), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2069
  all_goals try rfl

def inst2073 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+28) else {s with rip := s.rip+2}

theorem at_inst2073 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2073) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 28, 2⟩] s (inst2073 s) := by
  apply wrapperAt e.geometry (size os _) 2073 ⟨.jcc .ne 28, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2073
  all_goals try rfl

def inst2075 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+24)) 29 s.flags,rip := s.rip+6}

theorem at_inst2075 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2075) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 24}) (.imm 29), 6⟩] s (inst2075 s) := by
  apply wrapperAt e.geometry (size os _) 2075 ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 24}) (.imm 29), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2075
  all_goals try rfl

def inst2081 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+20) else {s with rip := s.rip+2}

theorem at_inst2081 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2081) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 20, 2⟩] s (inst2081 s) := by
  apply wrapperAt e.geometry (size os _) 2081 ⟨.jcc .e 20, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2081
  all_goals try rfl

def inst2083 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx 65 s.flags,rip := s.rip+4}

theorem at_inst2083 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2083) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 65), 4⟩] s (inst2083 s) := by
  apply wrapperAt e.geometry (size os _) 2083 ⟨.bin .cmp .q (.reg .rdx) (.imm 65), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2083
  all_goals try rfl

def inst2087 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+14) else {s with rip := s.rip+2}

theorem at_inst2087 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2087) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 14, 2⟩] s (inst2087 s) := by
  apply wrapperAt e.geometry (size os _) 2087 ⟨.jcc .ne 14, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2087
  all_goals try rfl

end Quic.OnClientHello.X86_64
