import Proofs.QuicOnClientHelloSelection
import Proofs.QuicOnClientHelloX86Required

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

def inst2359 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rsp+24)},rip := s.rip+5}

theorem at_inst2359 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2359) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 24}), 5⟩] s (inst2359 s) := by
  apply wrapperAt e.geometry (size os _) 2359 ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 24}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2359
  all_goals try rfl

def inst2364 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := 65},rip := s.rip+6}

theorem at_inst2364 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2364) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .r13) (.imm 65), 6⟩] s (inst2364 s) := by
  apply wrapperAt e.geometry (size os _) 2364 ⟨.mov .d (.reg .r13) (.imm 65), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2364
  all_goals try rfl

def inst2370 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 29 s.flags,rip := s.rip+4}

theorem at_inst2370 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2370) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r12) (.imm 29), 4⟩] s (inst2370 s) := by
  apply wrapperAt e.geometry (size os _) 2370 ⟨.bin .cmp .q (.reg .r12) (.imm 29), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2370
  all_goals try rfl

def inst2374 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+6) else {s with rip := s.rip+2}

theorem at_inst2374 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2374) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 6, 2⟩] s (inst2374 s) := by
  apply wrapperAt e.geometry (size os _) 2374 ⟨.jcc .ne 6, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2374
  all_goals try rfl

def inst2376 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := 32},rip := s.rip+6}

theorem at_inst2376 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2376) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .r13) (.imm 32), 6⟩] s (inst2376 s) := by
  apply wrapperAt e.geometry (size os _) 2376 ⟨.mov .d (.reg .r13) (.imm 32), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2376
  all_goals try rfl

def inst2382 (s : Cpu) : Cpu :=
  let w := s.mem.readSize .q (s.regs.rsp+8)
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) (w-s.regs.r15), flags := Flags.sub .q w s.regs.r15 s.flags,rip := s.rip+5}

theorem at_inst2382 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2382) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.mem {base := some .rsp, disp := 8}) (.reg .r15), 5⟩] s (inst2382 s) := by
  apply wrapperAt e.geometry (size os _) 2382 ⟨.bin .sub .q (.mem {base := some .rsp, disp := 8}) (.reg .r15), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2382
  all_goals try rfl

def inst2387 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+30)

theorem at_inst2387 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2387) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 30), 2⟩] s (inst2387 s) := by
  apply wrapperAt e.geometry (size os _) 2387 ⟨.jmp (.rel 30), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2387
  all_goals try rfl

def inst2389 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbp+16)) 0 s.flags,rip := s.rip+5}

theorem at_inst2389 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2389) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbp, disp := 16}) (.imm 0), 5⟩] s (inst2389 s) := by
  apply wrapperAt e.geometry (size os _) 2389 ⟨.bin .cmp .q (.mem {base := some .rbp, disp := 16}) (.imm 0), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2389
  all_goals try rfl

def inst2394 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+75) else {s with rip := s.rip+2}

theorem at_inst2394 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2394) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 75, 2⟩] s (inst2394 s) := by
  apply wrapperAt e.geometry (size os _) 2394 ⟨.jcc .ne 75, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2394
  all_goals try rfl

def inst2396 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r13 := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst2396 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2396) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩] s (inst2396 s) := by
  apply wrapperAt e.geometry (size os _) 2396 ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2396
  all_goals try rfl

def inst2399 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := 29},rip := s.rip+6}

theorem at_inst2399 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2399) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .r12) (.imm 29), 6⟩] s (inst2399 s) := by
  apply wrapperAt e.geometry (size os _) 2399 ⟨.mov .d (.reg .r12) (.imm 29), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2399
  all_goals try rfl

def inst2409 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := 23},rip := s.rip+6}

theorem at_inst2409 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2409) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .r12) (.imm 23), 6⟩] s (inst2409 s) := by
  apply wrapperAt e.geometry (size os _) 2409 ⟨.mov .d (.reg .r12) (.imm 23), 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2409
  all_goals try rfl

end Quic.OnClientHello.X86_64
