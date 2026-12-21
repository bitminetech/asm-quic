import Proofs.QuicStreamTellX86CopyBack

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

def inst393 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem at_inst393 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 393) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst393 s) := by
  apply wrapperAt e.geometry (size os _) 393 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst393
  all_goals try rfl

def inst398 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+8)},rip := s.rip+5}

theorem at_inst398 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 398) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 8}), 5⟩] s (inst398 s) := by
  apply wrapperAt e.geometry (size os _) 398 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 8}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst398
  all_goals try rfl

def inst403 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rcx+24) s.regs.rdx,rip := s.rip+4}

theorem at_inst403 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 403) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rcx, disp := 24}) (.reg .rdx), 4⟩] s (inst403 s) := by
  apply wrapperAt e.geometry (size os _) 403 ⟨.mov .q (.mem {base := some .rcx, disp := 24}) (.reg .rdx), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst403
  all_goals try rfl

def inst407 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rcx+32},rip := s.rip+4}

theorem at_inst407 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 407) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rcx, disp := 32}, 4⟩] s (inst407 s) := by
  apply wrapperAt e.geometry (size os _) 407 ⟨.lea .q .rdi {base := some .rcx, disp := 32}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst407
  all_goals try rfl

def inst411 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13+24},rip := s.rip+4}

theorem at_inst411 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 411) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .r13, disp := 24}, 4⟩] s (inst411 s) := by
  apply wrapperAt e.geometry (size os _) 411 ⟨.lea .q .rsi {base := some .r13, disp := 24}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst411
  all_goals try rfl

def inst415 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+8},rip := s.rip+5}

theorem at_inst415 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 415) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩] s (inst415 s) := by
  apply wrapperAt e.geometry (size os _) 415 ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst415
  all_goals try rfl

end Quic.StreamTell.X86_64
