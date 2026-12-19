import Proofs.QuicTPReadX86FirstField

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

def payloadOp0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rax},rip := s.rip+3}

theorem payloadOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 396) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rax),3⟩] s (payloadOp0 s) := by
  apply wrapperAt e.geometry (size os _) 396 ⟨.mov .q (.reg .r12) (.reg .rax),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar payloadOp0
  all_goals try rfl

def payloadOp1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r12 + s.regs.rdx},rip := s.rip+4}

theorem payloadOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 399) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .r12, index := some .rdx},4⟩] s (payloadOp1 s) := by
  apply wrapperAt e.geometry (size os _) 399 ⟨.lea .q .rcx {base := some .r12, index := some .rdx},4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar payloadOp1
  all_goals try rfl

def payloadOp2 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) s.regs.rcx,rip := s.rip+5}

theorem payloadOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 403) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx),5⟩] s (payloadOp2 s) := by
  apply wrapperAt e.geometry (size os _) 403 ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar payloadOp2
  all_goals try rfl

def payloadOp3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+8)},rip := s.rip+5}

theorem payloadOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 408) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}),5⟩] s (payloadOp3 s) := by
  apply wrapperAt e.geometry (size os _) 408 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar payloadOp3
  all_goals try rfl

def payloadOp4 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 16 s.flags,rip := s.rip+4}

theorem payloadOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 413) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.imm 16),4⟩] s (payloadOp4 s) := by
  apply wrapperAt e.geometry (size os _) 413 ⟨.bin .cmp .q (.reg .rcx) (.imm 16),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar payloadOp4
  all_goals try rfl

def payloadOp5 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+885) else {s with rip := s.rip+6}

theorem payloadOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 417) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 885,6⟩] s (payloadOp5 s) := by
  apply wrapperAt e.geometry (size os _) 417 ⟨.jcc .a 885,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar payloadOp5
  all_goals try rfl

def payloadOp6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rsp+24)},rip := s.rip+5}

theorem payloadOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1308) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 24}),5⟩] s (payloadOp6 s) := by
  apply wrapperAt e.geometry (size os _) 1308 ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 24}),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar payloadOp6
  all_goals try rfl

def payloadOp7 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+(-1210))

theorem payloadOpStep7 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1313) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel (-1210)),5⟩] s (payloadOp7 s) := by
  apply wrapperAt e.geometry (size os _) 1313 ⟨.jmp (.rel (-1210)),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar payloadOp7
  all_goals try rfl

end Quic.TPRead.X86_64
