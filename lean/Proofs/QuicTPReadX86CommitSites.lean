import Proofs.QuicTPReadX86Parsed
import Proofs.QuicTPReadTransmit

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

def outputOp0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp},rip := s.rip+3}

theorem outputOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1365) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .rbp),3⟩] s (outputOp0 s) := by
  apply wrapperAt e.geometry (size os _) 1365 ⟨.mov .q (.reg .rsi) (.reg .rbp),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp0
  all_goals try rfl

def outputOp1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx+2040},rip := s.rip+7}

theorem outputOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1368) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rbx, disp := 2040},7⟩] s (outputOp1 s) := by
  apply wrapperAt e.geometry (size os _) 1368 ⟨.lea .q .rdi {base := some .rbx, disp := 2040},7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp1
  all_goals try rfl

def outputOp2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 72},rip := s.rip+5}

theorem outputOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1375) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rcx) (.imm 72),5⟩] s (outputOp2 s) := by
  apply wrapperAt e.geometry (size os _) 1375 ⟨.mov .d (.reg .rcx) (.imm 72),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp2
  all_goals try rfl

def outputOp3 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.mem.readSize .q s.regs.rsp &&& 4) s.undefBit.1 s.flags,rip := s.rip+8}

theorem outputOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1382) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.mem {base := some .rsp}) (.imm 4),8⟩] s (outputOp3 s) := by
  apply wrapperAt e.geometry (size os _) 1382 ⟨.bin .test .q (.mem {base := some .rsp}) (.imm 4),8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp3
  all_goals try rfl

def outputOp4 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2+22) else {s with rip := s.rip+2}

theorem outputOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1390) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 22,2⟩] s (outputOp4 s) := by
  apply wrapperAt e.geometry (size os _) 1390 ⟨.jcc .e 22,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp4
  all_goals try rfl

def outputOp5 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx+144},rip := s.rip+7}

theorem outputOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1392) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rbx, disp := 144},7⟩] s (outputOp5 s) := by
  apply wrapperAt e.geometry (size os _) 1392 ⟨.lea .q .rdi {base := some .rbx, disp := 144},7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp5
  all_goals try rfl

def outputOp6 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 16},rip := s.rip+5}

theorem outputOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1399) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rcx) (.imm 16),5⟩] s (outputOp6 s) := by
  apply wrapperAt e.geometry (size os _) 1399 ⟨.mov .d (.reg .rcx) (.imm 16),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp6
  all_goals try rfl

def outputOp7 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbx+72) (s.mem.readSize .q (s.regs.rbx+72) ||| 65536),flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) ||| 65536) s.undefBit.1 s.flags,rip := s.rip+8}

theorem outputOpStep7 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1406) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.mem {base := some .rbx, disp := 72}) (.imm 65536),8⟩] s (outputOp7 s) := by
  apply wrapperAt e.geometry (size os _) 1406 ⟨.bin .or .q (.mem {base := some .rbx, disp := 72}) (.imm 65536),8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp7
  all_goals try rfl

def outputOp8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+2056)},rip := s.rip+7}

theorem outputOpStep8 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1414) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2056}),7⟩] s (outputOp8 s) := by
  apply wrapperAt e.geometry (size os _) 1414 ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2056}),7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp8
  all_goals try rfl

def outputOp9 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbx+2112)) s.flags,rip := s.rip+7}

theorem outputOpStep9 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1421) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 2112}),7⟩] s (outputOp9 s) := by
  apply wrapperAt e.geometry (size os _) 1421 ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 2112}),7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp9
  all_goals try rfl

def outputOp10 (s : Cpu) : Cpu :=
  if Cc.be.eval s.flags then s.setRipChecked (s.rip+2+7) else {s with rip := s.rip+2}

theorem outputOpStep10 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1428) :
    Path engine os.profile a.b [observe s ⟨.jcc .be 7,2⟩] s (outputOp10 s) := by
  apply wrapperAt e.geometry (size os _) 1428 ⟨.jcc .be 7,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp10
  all_goals try rfl

def outputOp11 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+2112) s.regs.rax,rip := s.rip+7}

theorem outputOpStep11 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1430) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbx, disp := 2112}) (.reg .rax),7⟩] s (outputOp11 s) := by
  apply wrapperAt e.geometry (size os _) 1430 ⟨.mov .q (.mem {base := some .rbx, disp := 2112}) (.reg .rax),7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp11
  all_goals try rfl

def outputOp12 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem outputOpStep12 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1437) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩] s (outputOp12 s) := by
  apply wrapperAt e.geometry (size os _) 1437 ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp12
  all_goals try rfl

def outputOp13 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+5)

theorem outputOpStep13 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1439) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 5),2⟩] s (outputOp13 s) := by
  apply wrapperAt e.geometry (size os _) 1439 ⟨.jmp (.rel 5),2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar outputOp13
  all_goals try rfl

end Quic.TPRead.X86_64
