import Proofs.QuicTPReadX86TokenGuard
import Proofs.QuicTPReadTokenStore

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

def tokenMove0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+168},rip := s.rip+8}

theorem tokenMoveStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 988) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 168},8⟩] s (tokenMove0 s) := by
  apply wrapperAt e.geometry (size os _) 988 ⟨.lea .q .rdi {base := some .rsp, disp := 168},8⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove0
  all_goals try rfl

def tokenMove1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12},rip := s.rip+3}

theorem tokenMoveStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 996) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r12),3⟩] s (tokenMove1 s) := by
  apply wrapperAt e.geometry (size os _) 996 ⟨.mov .q (.reg .rsi) (.reg .r12),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove1
  all_goals try rfl

def tokenMove2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 16},rip := s.rip+5}

theorem tokenMoveStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 999) :
    Path engine os.profile a.b [observe s ⟨.mov .d (.reg .rdx) (.imm 16),5⟩] s (tokenMove2 s) := by
  apply wrapperAt e.geometry (size os _) 999 ⟨.mov .d (.reg .rdx) (.imm 16),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove2
  all_goals try rfl

def tokenMove3 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi},rip := s.rip+3}

theorem tokenMoveStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1004) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rdi),3⟩] s (tokenMove3 s) := by
  apply wrapperAt e.geometry (size os _) 1004 ⟨.mov .q (.reg .rcx) (.reg .rdi),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove3
  all_goals try rfl

def tokenMove4 (s : Cpu) : Cpu :=
  let v := s.regs.rcx ||| s.regs.rsi
  {s.undefBit.2 with regs := {s.regs with rcx := v},flags := Flags.logic .q v s.undefBit.1 s.flags,rip := s.rip+3}

theorem tokenMoveStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1007) :
    Path engine os.profile a.b [observe s ⟨.bin .or .q (.reg .rcx) (.reg .rsi),3⟩] s (tokenMove4 s) := by
  apply wrapperAt e.geometry (size os _) 1007 ⟨.bin .or .q (.reg .rcx) (.reg .rsi),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove4
  all_goals try rfl

def tokenMove5 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (Value.trunc .b s.regs.rcx &&& 7) s.undefBit.1 s.flags,rip := s.rip+3}

theorem tokenMoveStep5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1010) :
    Path engine os.profile a.b [observe s ⟨.bin .test .b (.reg .rcx) (.imm 7),3⟩] s (tokenMove5 s) := by
  apply wrapperAt e.geometry (size os _) 1010 ⟨.bin .test .b (.reg .rcx) (.imm 7),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove5
  all_goals try rfl

def tokenMove6 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+36) else {s with rip := s.rip+2}

theorem tokenMoveStep6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1013) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 36,2⟩] s (tokenMove6 s) := by
  apply wrapperAt e.geometry (size os _) 1013 ⟨.jcc .ne 36,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove6
  all_goals try rfl

def tokenMove7 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) s.regs.rdx,rip := s.rip+5}

theorem tokenMoveStep7 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1015) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdx),5⟩] s (tokenMove7 s) := by
  apply wrapperAt e.geometry (size os _) 1015 ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdx),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove7
  all_goals try rfl

def tokenMove8 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx},rip := s.rip+4}

theorem tokenMoveStep8 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1020) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rdi, index := some .rdx},4⟩] s (tokenMove8 s) := by
  apply wrapperAt e.geometry (size os _) 1020 ⟨.lea .q .rcx {base := some .rdi, index := some .rdx},4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove8
  all_goals try rfl

def tokenMove9 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+88) s.regs.rcx,rip := s.rip+5}

theorem tokenMoveStep9 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1024) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rcx),5⟩] s (tokenMove9 s) := by
  apply wrapperAt e.geometry (size os _) 1024 ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rcx),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove9
  all_goals try rfl

def tokenMove10 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+80},rip := s.rip+5}

theorem tokenMoveStep10 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1029) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 80},5⟩] s (tokenMove10 s) := by
  apply wrapperAt e.geometry (size os _) 1029 ⟨.lea .q .rdx {base := some .rsp, disp := 80},5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove10
  all_goals try rfl

def tokenMove11 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+80)},rip := s.rip+5}

theorem tokenMoveStep11 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1039) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 80}),5⟩] s (tokenMove11 s) := by
  apply wrapperAt e.geometry (size os _) 1039 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 80}),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove11
  all_goals try rfl

def tokenMove12 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+88)},rip := s.rip+5}

theorem tokenMoveStep12 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1044) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}),5⟩] s (tokenMove12 s) := by
  apply wrapperAt e.geometry (size os _) 1044 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove12
  all_goals try rfl

def tokenMove13 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2+8)

theorem tokenMoveStep13 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1049) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 8),2⟩] s (tokenMove13 s) := by
  apply wrapperAt e.geometry (size os _) 1049 ⟨.jmp (.rel 8),2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove13
  all_goals try rfl

def tokenMove14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx},rip := s.rip+3}

theorem tokenMoveStep14 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1051) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx),3⟩] s (tokenMove14 s) := by
  apply wrapperAt e.geometry (size os _) 1051 ⟨.mov .q (.reg .rcx) (.reg .rdx),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove14
  all_goals try rfl

def tokenMove15 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi},rip := s.rip+3}

theorem tokenMoveStep15 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1056) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.reg .rdi),3⟩] s (tokenMove15 s) := by
  apply wrapperAt e.geometry (size os _) 1056 ⟨.mov .q (.reg .rax) (.reg .rdi),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove15
  all_goals try rfl

def tokenMove16 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+244)

theorem tokenMoveStep16 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 1059) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 244),5⟩] s (tokenMove16 s) := by
  apply wrapperAt e.geometry (size os _) 1059 ⟨.jmp (.rel 244),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tokenMove16
  all_goals try rfl

end Quic.TPRead.X86_64
