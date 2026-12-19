import Proofs.QuicTPReadX86Numeric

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

def roleOp0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags,rip := s.rip+5}

theorem roleOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 881) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0),5⟩] s (roleOp0 s) := by
  apply wrapperAt e.geometry (size os _) 881 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar roleOp0
  all_goals try rfl

def roleOp1 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+549) else {s with rip := s.rip+6}

theorem roleOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 886) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 549,6⟩] s (roleOp1 s) := by
  apply wrapperAt e.geometry (size os _) 886 ⟨.jcc .ne 549,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar roleOp1
  all_goals try rfl

def roleOp2 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags,rip := s.rip+5}

theorem roleOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 965) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0),5⟩] s (roleOp2 s) := by
  apply wrapperAt e.geometry (size os _) 965 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar roleOp2
  all_goals try rfl

def roleOp3 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+465) else {s with rip := s.rip+6}

theorem roleOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 970) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 465,6⟩] s (roleOp3 s) := by
  apply wrapperAt e.geometry (size os _) 970 ⟨.jcc .ne 465,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar roleOp3
  all_goals try rfl

def roleOp4 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags,rip := s.rip+5}

theorem roleOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1167) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0),5⟩] s (roleOp4 s) := by
  apply wrapperAt e.geometry (size os _) 1167 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar roleOp4
  all_goals try rfl

def roleOp5 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+263) else {s with rip := s.rip+6}

theorem roleOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1172) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 263,6⟩] s (roleOp5 s) := by
  apply wrapperAt e.geometry (size os _) 1172 ⟨.jcc .ne 263,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar roleOp5
  all_goals try rfl

end Quic.TPRead.X86_64
