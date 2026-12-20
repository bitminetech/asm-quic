import Proofs.QuicOnClientHelloX86ReaderRuns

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

def inst2434 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst2434 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2434) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (inst2434 s) := by
  apply wrapperAt e.geometry (size os _) 2434 ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2434
  all_goals try rfl

def inst2437 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+72) else {s with rip := s.rip+2}

theorem at_inst2437 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2437) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 72, 2⟩] s (inst2437 s) := by
  apply wrapperAt e.geometry (size os _) 2437 ⟨.jcc .ne 72, 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2437
  all_goals try rfl

def inst2439 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+8) s.regs.r12,rip := s.rip+4}

theorem at_inst2439 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2439) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 8}) (.reg .r12), 4⟩] s (inst2439 s) := by
  apply wrapperAt e.geometry (size os _) 2439 ⟨.mov .q (.mem {base := some .rbp, disp := 8}) (.reg .r12), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2439
  all_goals try rfl

def inst2443 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+8)},rip := s.rip+5}

theorem at_inst2443 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2443) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩] s (inst2443 s) := by
  apply wrapperAt e.geometry (size os _) 2443 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2443
  all_goals try rfl

def inst2448 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+632) s.regs.rcx,rip := s.rip+7}

theorem at_inst2448 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2448) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 632}) (.reg .rcx), 7⟩] s (inst2448 s) := by
  apply wrapperAt e.geometry (size os _) 2448 ⟨.mov .q (.mem {base := some .rbp, disp := 632}) (.reg .rcx), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2448
  all_goals try rfl

def inst2455 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+640) s.regs.r13,rip := s.rip+7}

theorem at_inst2455 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2455) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 640}) (.reg .r13), 7⟩] s (inst2455 s) := by
  apply wrapperAt e.geometry (size os _) 2455 ⟨.mov .q (.mem {base := some .rbp, disp := 640}) (.reg .r13), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2455
  all_goals try rfl

def inst2462 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+47)

theorem at_inst2462 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2462) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 47), 2⟩] s (inst2462 s) := by
  apply wrapperAt e.geometry (size os _) 2462 ⟨.jmp (.rel 47), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2462
  all_goals try rfl

end Quic.OnClientHello.X86_64
