import Proofs.QuicStreamTellX86Inspect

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

def inst290 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := s.regs.rax &&& 18446744073709551608},flags := Flags.logic .q (s.regs.rax &&& 18446744073709551608) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst290 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 290) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩] s (inst290 s) := by
  apply wrapperAt e.geometry (size os _) 290 ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst290
  all_goals try rfl

def inst294 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-32},flags := Flags.sub .q s.regs.rax 32 s.flags,rip := s.rip+4}

theorem at_inst294 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 294) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rax) (.imm 32), 4⟩] s (inst294 s) := by
  apply wrapperAt e.geometry (size os _) 294 ⟨.bin .sub .q (.reg .rax) (.imm 32), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst294
  all_goals try rfl

def inst298 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r13+16)},rip := s.rip+4}

theorem at_inst298 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 298) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .r13, disp := 16}), 4⟩] s (inst298 s) := by
  apply wrapperAt e.geometry (size os _) 298 ⟨.mov .q (.reg .rcx) (.mem {base := some .r13, disp := 16}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst298
  all_goals try rfl

def inst302 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx s.regs.rax s.flags,rip := s.rip+3}

theorem at_inst302 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 302) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩] s (inst302 s) := by
  apply wrapperAt e.geometry (size os _) 302 ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst302
  all_goals try rfl

def inst305 (s : Cpu) : Cpu :=
  if Cc.be.eval s.flags then s.setRipChecked (s.rip+2+3) else {s with rip := s.rip+2}

theorem at_inst305 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 305) :
    Path engine os.profile a.b [observe s ⟨.jcc .be 3, 2⟩] s (inst305 s) := by
  apply wrapperAt e.geometry (size os _) 305 ⟨.jcc .be 3, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst305
  all_goals try rfl

def inst307 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rax},rip := s.rip+3}

theorem at_inst307 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 307) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩] s (inst307 s) := by
  apply wrapperAt e.geometry (size os _) 307 ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst307
  all_goals try rfl

def inst310 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rcx,rip := s.rip+5}

theorem at_inst310 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 310) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rcx), 5⟩] s (inst310 s) := by
  apply wrapperAt e.geometry (size os _) 310 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rcx), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst310
  all_goals try rfl

def inst315 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rcx+39},rip := s.rip+4}

theorem at_inst315 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 315) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rcx, disp := 39}, 4⟩] s (inst315 s) := by
  apply wrapperAt e.geometry (size os _) 315 ⟨.lea .q .rsi {base := some .rcx, disp := 39}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst315
  all_goals try rfl

def inst319 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rsi := s.regs.rsi &&& 18446744073709551608},flags := Flags.logic .q (s.regs.rsi &&& 18446744073709551608) s.undefBit.1 s.flags,rip := s.rip+4}

theorem at_inst319 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 319) :
    Path engine os.profile a.b [observe s ⟨.bin .and .q (.reg .rsi) (.imm (-8)), 4⟩] s (inst319 s) := by
  apply wrapperAt e.geometry (size os _) 319 ⟨.bin .and .q (.reg .rsi) (.imm (-8)), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst319
  all_goals try rfl

end Quic.StreamTell.X86_64
