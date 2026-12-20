import Proofs.QuicOnClientHelloX86Epilogue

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

def inst19 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp) s.regs.rax, rip := s.rip+4}

theorem at_inst19 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 19) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩] s (inst19 s) := by
  apply wrapperAt e.geometry (size os _) 19 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst19
  all_goals try rfl

def inst23 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rax, rip := s.rip+5}

theorem at_inst23 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 23) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩] s (inst23 s) := by
  apply wrapperAt e.geometry (size os _) 23 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst23
  all_goals try rfl

def inst28 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.rax, rip := s.rip+5}

theorem at_inst28 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 28) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩] s (inst28 s) := by
  apply wrapperAt e.geometry (size os _) 28 ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst28
  all_goals try rfl

def inst33 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsi},rip := s.rip+3}

theorem at_inst33 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 33) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩] s (inst33 s) := by
  apply wrapperAt e.geometry (size os _) 33 ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst33
  all_goals try rfl

def inst36 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-s.regs.rdi},flags := Flags.sub .q s.regs.rcx s.regs.rdi s.flags,rip := s.rip+3}

theorem at_inst36 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 36) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩] s (inst36 s) := by
  apply wrapperAt e.geometry (size os _) 36 ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst36
  all_goals try rfl

def inst39 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+2419) else {s with rip := s.rip+6}

theorem at_inst39 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 39) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 2419, 6⟩] s (inst39 s) := by
  apply wrapperAt e.geometry (size os _) 39 ⟨.jcc .b 2419, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst39
  all_goals try rfl

def inst45 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 2 s.flags,rip := s.rip+4}

theorem at_inst45 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 45) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 2), 4⟩] s (inst45 s) := by
  apply wrapperAt e.geometry (size os _) 45 ⟨.bin .cmp .q (.reg .rcx) (.imm 2), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst45
  all_goals try rfl

def inst49 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+2409) else {s with rip := s.rip+6}

theorem at_inst49 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 49) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 2409, 6⟩] s (inst49 s) := by
  apply wrapperAt e.geometry (size os _) 49 ⟨.jcc .b 2409, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst49
  all_goals try rfl

def inst2464 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 306},rip := s.rip+5}

theorem at_inst2464 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2464) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 306), 5⟩] s (inst2464 s) := by
  apply wrapperAt e.geometry (size os _) 2464 ⟨.mov .d (.reg .rax) (.imm 306), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2464
  all_goals try rfl

def inst2469 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+40)

theorem at_inst2469 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2469) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 40), 2⟩] s (inst2469 s) := by
  apply wrapperAt e.geometry (size os _) 2469 ⟨.jmp (.rel 40), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2469
  all_goals try rfl

def inst2471 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 303},rip := s.rip+5}

theorem at_inst2471 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2471) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 303), 5⟩] s (inst2471 s) := by
  apply wrapperAt e.geometry (size os _) 2471 ⟨.mov .d (.reg .rax) (.imm 303), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2471
  all_goals try rfl

def inst2476 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+33)

theorem at_inst2476 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2476) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 33), 2⟩] s (inst2476 s) := by
  apply wrapperAt e.geometry (size os _) 2476 ⟨.jmp (.rel 33), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2476
  all_goals try rfl

def inst2478 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 326},rip := s.rip+5}

theorem at_inst2478 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2478) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 326), 5⟩] s (inst2478 s) := by
  apply wrapperAt e.geometry (size os _) 2478 ⟨.mov .d (.reg .rax) (.imm 326), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2478
  all_goals try rfl

def inst2483 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+26)

theorem at_inst2483 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2483) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 26), 2⟩] s (inst2483 s) := by
  apply wrapperAt e.geometry (size os _) 2483 ⟨.jmp (.rel 26), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2483
  all_goals try rfl

def inst2485 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 296},rip := s.rip+5}

theorem at_inst2485 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2485) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 296), 5⟩] s (inst2485 s) := by
  apply wrapperAt e.geometry (size os _) 2485 ⟨.mov .d (.reg .rax) (.imm 296), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2485
  all_goals try rfl

def inst2490 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+19)

theorem at_inst2490 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2490) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 19), 2⟩] s (inst2490 s) := by
  apply wrapperAt e.geometry (size os _) 2490 ⟨.jmp (.rel 19), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2490
  all_goals try rfl

def inst2492 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 376},rip := s.rip+5}

theorem at_inst2492 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2492) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 376), 5⟩] s (inst2492 s) := by
  apply wrapperAt e.geometry (size os _) 2492 ⟨.mov .d (.reg .rax) (.imm 376), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2492
  all_goals try rfl

def inst2497 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+12)

theorem at_inst2497 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2497) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 12), 2⟩] s (inst2497 s) := by
  apply wrapperAt e.geometry (size os _) 2497 ⟨.jmp (.rel 12), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2497
  all_goals try rfl

def inst2499 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 10},rip := s.rip+5}

theorem at_inst2499 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2499) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 10), 5⟩] s (inst2499 s) := by
  apply wrapperAt e.geometry (size os _) 2499 ⟨.mov .d (.reg .rax) (.imm 10), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2499
  all_goals try rfl

def inst2504 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+5)

theorem at_inst2504 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2504) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 5), 2⟩] s (inst2504 s) := by
  apply wrapperAt e.geometry (size os _) 2504 ⟨.jmp (.rel 5), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2504
  all_goals try rfl

def inst2506 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 365},rip := s.rip+5}

theorem at_inst2506 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2506) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rax) (.imm 365), 5⟩] s (inst2506 s) := by
  apply wrapperAt e.geometry (size os _) 2506 ⟨.mov .d (.reg .rax) (.imm 365), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2506
  all_goals try rfl

end Quic.OnClientHello.X86_64
