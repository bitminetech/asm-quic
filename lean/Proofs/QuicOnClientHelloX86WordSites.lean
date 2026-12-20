import Proofs.QuicOnClientHelloField
import Proofs.QuicOnClientHelloX86Enter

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

def wordOffset : Field → Nat
  | .legacy => 55
  | .suites => 280
  | .suite => 419
  | .block => 725
  | .tag => 860
  | .length => 973
  | .version => 1278
  | .groups => 1409
  | .group => 1548
  | .shares => 1687
  | .shareGroup => 1826
  | .shareLength => 1941

def prep0 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rdi,rip := s.rip+5}

theorem at_prep0 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 0)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩] s (prep0 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 0) ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep0
  all_goals try rfl

def prep5 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rsi,rip := s.rip+5}

theorem at_prep5 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 5)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rsi), 5⟩] s (prep5 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 5) ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rsi), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep5
  all_goals try rfl

def prep10 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .b s.regs.rax (s.mem.readSize .b s.regs.rdi)},rip := s.rip+2}

theorem at_prep10 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 10)) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.reg .rax) (.mem {base := some .rdi}), 2⟩] s (prep10 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 10) ⟨.mov .b (.reg .rax) (.mem {base := some .rdi}), 2⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep10
  all_goals try rfl

def prep12 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+32) (Value.trunc .b s.regs.rax),rip := s.rip+4}

theorem at_prep12 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 12)) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rsp, disp := 32}) (.reg .rax), 4⟩] s (prep12 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 12) ⟨.mov .b (.mem {base := some .rsp, disp := 32}) (.reg .rax), 4⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep12
  all_goals try rfl

def prep16 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .b s.regs.rax (s.mem.readSize .b (s.regs.rdi+1))},rip := s.rip+3}

theorem at_prep16 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 16)) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.reg .rax) (.mem {base := some .rdi, disp := 1}), 3⟩] s (prep16 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 16) ⟨.mov .b (.reg .rax) (.mem {base := some .rdi, disp := 1}), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep16
  all_goals try rfl

def prep19 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+33) (Value.trunc .b s.regs.rax),rip := s.rip+4}

theorem at_prep19 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 19)) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rsp, disp := 33}) (.reg .rax), 4⟩] s (prep19 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 19) ⟨.mov .b (.mem {base := some .rsp, disp := 33}) (.reg .rax), 4⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep19
  all_goals try rfl

def prep23 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 2,rip := s.rip+9}

theorem at_prep23 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 23)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 2), 9⟩] s (prep23 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 23) ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 2), 9⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep23
  all_goals try rfl

def prep32 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32},rip := s.rip+5}

theorem at_prep32 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 32)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩] s (prep32 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 32) ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep32
  all_goals try rfl

def prep37 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+40},rip := s.rip+5}

theorem at_prep37 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 37)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (prep37 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 37) ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep37
  all_goals try rfl

def prep42 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+48},rip := s.rip+5}

theorem at_prep42 (k : Field) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 42)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (prep42 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 42) ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep42
  all_goals try rfl

end Quic.OnClientHello.X86_64
