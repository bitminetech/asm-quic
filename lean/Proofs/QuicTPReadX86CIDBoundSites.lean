import Proofs.QuicTPReadX86Role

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

def cidOp0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem cidOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 892) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 16}),5⟩] s (cidOp0 s) := by
  apply wrapperAt e.geometry (size os _) 892 ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 16}),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar cidOp0
  all_goals try rfl

def cidOp1 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 20 s.flags,rip := s.rip+4}

theorem cidOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 897) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.imm 20),4⟩] s (cidOp1 s) := by
  apply wrapperAt e.geometry (size os _) 897 ⟨.bin .cmp .q (.reg .r8) (.imm 20),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar cidOp1
  all_goals try rfl

def cidOp2 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+534) else {s with rip := s.rip+6}

theorem cidOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 901) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 534,6⟩] s (cidOp2 s) := by
  apply wrapperAt e.geometry (size os _) 901 ⟨.jcc .a 534,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar cidOp2
  all_goals try rfl

def cidOp3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem cidOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1097) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 16}),5⟩] s (cidOp3 s) := by
  apply wrapperAt e.geometry (size os _) 1097 ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 16}),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar cidOp3
  all_goals try rfl

def cidOp4 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 20 s.flags,rip := s.rip+4}

theorem cidOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1102) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.imm 20),4⟩] s (cidOp4 s) := by
  apply wrapperAt e.geometry (size os _) 1102 ⟨.bin .cmp .q (.reg .r8) (.imm 20),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar cidOp4
  all_goals try rfl

def cidOp5 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+329) else {s with rip := s.rip+6}

theorem cidOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1106) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 329,6⟩] s (cidOp5 s) := by
  apply wrapperAt e.geometry (size os _) 1106 ⟨.jcc .a 329,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar cidOp5
  all_goals try rfl

def cidOp6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rsp+16)},rip := s.rip+5}

theorem cidOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1192) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 16}),5⟩] s (cidOp6 s) := by
  apply wrapperAt e.geometry (size os _) 1192 ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 16}),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar cidOp6
  all_goals try rfl

def cidOp7 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r8 20 s.flags,rip := s.rip+4}

theorem cidOpStep7 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1197) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r8) (.imm 20),4⟩] s (cidOp7 s) := by
  apply wrapperAt e.geometry (size os _) 1197 ⟨.bin .cmp .q (.reg .r8) (.imm 20),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar cidOp7
  all_goals try rfl

def cidOp8 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+234) else {s with rip := s.rip+6}

theorem cidOpStep8 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1201) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 234,6⟩] s (cidOp8 s) := by
  apply wrapperAt e.geometry (size os _) 1201 ⟨.jcc .a 234,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar cidOp8
  all_goals try rfl

end Quic.TPRead.X86_64
