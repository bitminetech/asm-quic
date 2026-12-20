import Proofs.QuicOnClientHelloX86OctetCertify

namespace Quic.OnClientHello.X86_64.Octet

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

def prep0 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rdi,rip := s.rip+5}

theorem at_prep0 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 0)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩] s (prep0 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 0) ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep0
  all_goals try rfl

def prep5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .b s.regs.rax (s.mem.readSize .b s.regs.rdi)},rip := s.rip+2}

theorem at_prep5 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 5)) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.reg .rax) (.mem {base := some .rdi}), 2⟩] s (prep5 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 5) ⟨.mov .b (.reg .rax) (.mem {base := some .rdi}), 2⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep5
  all_goals try rfl

def prep7 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+32) (Value.trunc .b s.regs.rax),rip := s.rip+4}

theorem at_prep7 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 7)) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rsp, disp := 32}) (.reg .rax), 4⟩] s (prep7 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 7) ⟨.mov .b (.mem {base := some .rsp, disp := 32}) (.reg .rax), 4⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep7
  all_goals try rfl

def prep11 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 1,rip := s.rip+9}

theorem at_prep11 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 11)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 1), 9⟩] s (prep11 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 11) ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 1), 9⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep11
  all_goals try rfl

def prep20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32},rip := s.rip+5}

theorem at_prep20 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 20)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩] s (prep20 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 20) ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep20
  all_goals try rfl

def prep25 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+40},rip := s.rip+5}

theorem at_prep25 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 25)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (prep25 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 25) ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep25
  all_goals try rfl

def prep30 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+48},rip := s.rip+5}

theorem at_prep30 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 30)) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩] s (prep30 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 30) ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar prep30
  all_goals try rfl

end Quic.OnClientHello.X86_64.Octet
