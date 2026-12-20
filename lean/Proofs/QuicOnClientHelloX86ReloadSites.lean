import Proofs.QuicOnClientHelloX86DecodeWord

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

def reload52 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+56)},rip := s.rip+5}

theorem at_reload52 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 52)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩] s (reload52 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 52) ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar reload52
  all_goals try rfl

def reload57 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rsp+64)},rip := s.rip+5}

theorem at_reload57 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 57)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 64}), 5⟩] s (reload57 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 57) ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 64}), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar reload57
  all_goals try rfl

def reload62 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_reload62 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 62)) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (reload62 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 62) ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar reload62
  all_goals try rfl

def checkDisplacement : Field → Int
  | .legacy => 2338
  | .suites => 2113
  | .suite => 1974
  | .block => 1668
  | .tag => 1533
  | .length => 1420
  | .version => 1115
  | .groups => 984
  | .group => 845
  | .shares => 706
  | .shareGroup => 567
  | .shareLength => 452

def reload65 (s : Cpu) : Cpu :=
  {s with rip := s.rip+6}

theorem at_reload65 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 65)) (skip : Cc.ne.eval s.flags = false) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne (checkDisplacement k), 6⟩] s (reload65 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 65) ⟨.jcc .ne (checkDisplacement k), 6⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar reload65
  all_goals try rfl

def reload71 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi+2},rip := s.rip+4}

theorem at_reload71 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 71)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rax {base := some .rdi, disp := 2}, 4⟩] s (reload71 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 71) ⟨.lea .q .rax {base := some .rdi, disp := 2}, 4⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar reload71
  all_goals try rfl

def reload75 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+48)},rip := s.rip+5}

theorem at_reload75 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 75)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩] s (reload75 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 75) ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar reload75
  all_goals try rfl

end Quic.OnClientHello.X86_64
