import Proofs.QuicTPReadX86Handler

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def gateOp0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+16)) 0 s.flags,rip := s.rip+6}

theorem gateOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1064) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 16}) (.imm 0),6⟩] s (gateOp0 s) := by
  apply wrapperAt e.geometry (size os _) 1064 ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 16}) (.imm 0),6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar gateOp0
  all_goals try rfl

def gateOp1 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+365) else {s with rip := s.rip+6}

theorem gateOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1070) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 365,6⟩] s (gateOp1 s) := by
  apply wrapperAt e.geometry (size os _) 1070 ⟨.jcc .ne 365,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar gateOp1
  all_goals try rfl

def gateOp2 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+227)

theorem gateOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1076) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 227),5⟩] s (gateOp2 s) := by
  apply wrapperAt e.geometry (size os _) 1076 ⟨.jmp (.rel 227),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar gateOp2
  all_goals try rfl

def gateOp3 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags,rip := s.rip+5}

theorem gateOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1081) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0),5⟩] s (gateOp3 s) := by
  apply wrapperAt e.geometry (size os _) 1081 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar gateOp3
  all_goals try rfl

def gateOp4 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+349) else {s with rip := s.rip+6}

theorem gateOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1086) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 349,6⟩] s (gateOp4 s) := by
  apply wrapperAt e.geometry (size os _) 1086 ⟨.jcc .ne 349,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar gateOp4
  all_goals try rfl

def gateOp5 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+211)

theorem gateOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1092) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 211),5⟩] s (gateOp5 s) := by
  apply wrapperAt e.geometry (size os _) 1092 ⟨.jmp (.rel 211),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar gateOp5
  all_goals try rfl

end Quic.TPRead.X86_64
