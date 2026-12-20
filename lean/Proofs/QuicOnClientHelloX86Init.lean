import Proofs.QuicOnClientHelloX86Begin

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

def init1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.rbp, rip := s.rip+1}

theorem atInit1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1) :
    Path engine os.profile a.b [observe s ⟨.push .q (.reg .rbp), 1⟩] s (init1 s) := by
  apply wrapperAt e.geometry (size os _) 1 ⟨.push .q (.reg .rbp), 1⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init1
  all_goals try rfl

def init2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.r12, rip := s.rip+2}

theorem atInit2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2) :
    Path engine os.profile a.b [observe s ⟨.push .q (.reg .r12), 2⟩] s (init2 s) := by
  apply wrapperAt e.geometry (size os _) 2 ⟨.push .q (.reg .r12), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init2
  all_goals try rfl

def init3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.r13, rip := s.rip+2}

theorem atInit3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 4) :
    Path engine os.profile a.b [observe s ⟨.push .q (.reg .r13), 2⟩] s (init3 s) := by
  apply wrapperAt e.geometry (size os _) 4 ⟨.push .q (.reg .r13), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init3
  all_goals try rfl

def init4 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.r14, rip := s.rip+2}

theorem atInit4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 6) :
    Path engine os.profile a.b [observe s ⟨.push .q (.reg .r14), 2⟩] s (init4 s) := by
  apply wrapperAt e.geometry (size os _) 6 ⟨.push .q (.reg .r14), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init4
  all_goals try rfl

def init5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) s.regs.r15, rip := s.rip+2}

theorem atInit5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 8) :
    Path engine os.profile a.b [observe s ⟨.push .q (.reg .r15), 2⟩] s (init5 s) := by
  apply wrapperAt e.geometry (size os _) 8 ⟨.push .q (.reg .r15), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init5
  all_goals try rfl

def init6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-104}, flags := Flags.sub .q s.regs.rsp 104 s.flags, rip := s.rip+4}

theorem atInit6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 10) :
    Path engine os.profile a.b [observe s ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩] s (init6 s) := by
  apply wrapperAt e.geometry (size os _) 10 ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init6
  all_goals try rfl

def init7 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rsi}, rip := s.rip+3}

theorem atInit7 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 14) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩] s (init7 s) := by
  apply wrapperAt e.geometry (size os _) 14 ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init7
  all_goals try rfl

def init8 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem atInit8 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 17) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] s (init8 s) := by
  apply wrapperAt e.geometry (size os _) 17 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar init8
  all_goals try rfl

end Quic.OnClientHello.X86_64
