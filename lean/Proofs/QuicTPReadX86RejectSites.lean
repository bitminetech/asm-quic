import Proofs.QuicTPReadX86Tag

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

def reject0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+64)},rip := s.rip+5}

theorem rejectStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 201) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}),5⟩] s (reject0 s) := by
  apply wrapperAt e.geometry (size os _) 201 ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar reject0
  all_goals try rfl

def reject1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rsp+72)},rip := s.rip+5}

theorem rejectStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 206) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 72}),5⟩] s (reject1 s) := by
  apply wrapperAt e.geometry (size os _) 206 ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 72}),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar reject1
  all_goals try rfl

def reject2 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem rejectStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 211) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩] s (reject2 s) := by
  apply wrapperAt e.geometry (size os _) 211 ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar reject2
  all_goals try rfl

def reject3 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+15}

theorem rejectStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 214) (take : Cc.ne.eval s.flags = true) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 15,2⟩] s (reject3 s) := by
  apply wrapperAt e.geometry (size os _) 214 ⟨.jcc .ne 15,2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  have canon : canonical (s.rip+2+15) = true := by
    rw [pc];simp only [BitVec.add_assoc]
    exact (e.executable _ (e.geometry.site (d := 231) (by rw [size os];decide))).2
  clear pc
  evaluateScalar reject3
  all_goals intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad))

def reject4 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem rejectStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 231) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩] s (reject4 s) := by
  apply wrapperAt e.geometry (size os _) 231 ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar reject4
  all_goals try rfl

def reject5 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rdx := 0},flags := Flags.logic .d 0 s.undefBit.1 s.flags,rip := s.rip+2}

theorem rejectStep5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 233) :
    Path engine os.profile a.b [observe s ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩] s (reject5 s) := by
  apply wrapperAt e.geometry (size os _) 233 ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar reject5
  all_goals try rfl

def reject6 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem rejectStep6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 235) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩] s (reject6 s) := by
  apply wrapperAt e.geometry (size os _) 235 ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar reject6
  all_goals try rfl

def reject7 (s : Cpu) : Cpu :=
  {s with rip := s.rip+6+1197}

theorem rejectStep7 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 238) (take : Cc.e.eval s.flags = true) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 1197,6⟩] s (reject7 s) := by
  apply wrapperAt e.geometry (size os _) 238 ⟨.jcc .e 1197,6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  have canon : canonical (s.rip+6+1197) = true := by
    rw [pc];simp only [BitVec.add_assoc]
    exact (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
  clear pc
  evaluateScalar reject7
  all_goals intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad))

end Quic.TPRead.X86_64
