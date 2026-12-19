import Proofs.QuicTPReadX86IntegerInput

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

def exactOp0 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+24)) s.flags,rip := s.rip+5}

theorem exactOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 624) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 24}),5⟩] s (exactOp0 s) := by
  apply wrapperAt e.geometry (size os _) 624 ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 24}),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar exactOp0
  all_goals try rfl

def exactOp1 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+806) else {s with rip := s.rip+6}

theorem exactOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 629) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 806,6⟩] s (exactOp1 s) := by
  apply wrapperAt e.geometry (size os _) 629 ⟨.jcc .ne 806,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar exactOp1
  all_goals try rfl

end Quic.TPRead.X86_64
