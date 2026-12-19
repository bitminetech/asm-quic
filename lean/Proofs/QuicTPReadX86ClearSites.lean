import Proofs.QuicTPReadX86CIDExecute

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

def clearOp0 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+295)

theorem clearOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 960) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 295),5⟩] s (clearOp0 s) := by
  apply wrapperAt e.geometry (size os _) 960 ⟨.jmp (.rel 295),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar clearOp0
  all_goals try rfl

def clearOp1 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+93)

theorem clearOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1165) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 93),2⟩] s (clearOp1 s) := by
  apply wrapperAt e.geometry (size os _) 1165 ⟨.jmp (.rel 93),2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar clearOp1
  all_goals try rfl

def clearOp2 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) 0,rip := s.rip+9}

theorem clearOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1260) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 0),9⟩] s (clearOp2 s) := by
  apply wrapperAt e.geometry (size os _) 1260 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 0),9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar clearOp2
  all_goals try rfl

def clearOp3 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 0,rip := s.rip+9}

theorem clearOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1269) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0),9⟩] s (clearOp3 s) := by
  apply wrapperAt e.geometry (size os _) 1269 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0),9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar clearOp3
  all_goals try rfl

def clearOp4 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) 0,rip := s.rip+9}

theorem clearOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1278) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 0),9⟩] s (clearOp4 s) := by
  apply wrapperAt e.geometry (size os _) 1278 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 0),9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar clearOp4
  all_goals try rfl

def clearOp5 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) 0,rip := s.rip+9}

theorem clearOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1287) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0),9⟩] s (clearOp5 s) := by
  apply wrapperAt e.geometry (size os _) 1287 ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0),9⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar clearOp5
  all_goals try rfl

def clearOp6 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rsp+80)) 0 s.flags,rip := s.rip+6}

theorem clearOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1296) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 80}) (.imm 0),6⟩] s (clearOp6 s) := by
  apply wrapperAt e.geometry (size os _) 1296 ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 80}) (.imm 0),6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar clearOp6
  all_goals try rfl

def clearOp7 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+133) else {s with rip := s.rip+6}

theorem clearOpStep7 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1302) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 133,6⟩] s (clearOp7 s) := by
  apply wrapperAt e.geometry (size os _) 1302 ⟨.jcc .e 133,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar clearOp7
  all_goals try rfl

end Quic.TPRead.X86_64
