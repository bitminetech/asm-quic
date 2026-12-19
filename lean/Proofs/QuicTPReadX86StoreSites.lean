import Proofs.QuicTPReadX86FindLimit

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

def writeOp0 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+0) s.regs.rdx,rip := s.rip+4}

theorem writeOpStep0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 646) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp}) (.reg .rdx),4⟩] s (writeOp0 s) := by
  apply wrapperAt e.geometry (size os _) 646 ⟨.mov .q (.mem {base := some .rbp}) (.reg .rdx),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp0
  all_goals try rfl

def writeOp1 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+653)

theorem writeOpStep1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 650) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 653),5⟩] s (writeOp1 s) := by
  apply wrapperAt e.geometry (size os _) 650 ⟨.jmp (.rel 653),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp1
  all_goals try rfl

def writeOp2 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+8) s.regs.rdx,rip := s.rip+4}

theorem writeOpStep2 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 674) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 8}) (.reg .rdx),4⟩] s (writeOp2 s) := by
  apply wrapperAt e.geometry (size os _) 674 ⟨.mov .q (.mem {base := some .rbp, disp := 8}) (.reg .rdx),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp2
  all_goals try rfl

def writeOp3 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+625)

theorem writeOpStep3 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 678) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 625),5⟩] s (writeOp3 s) := by
  apply wrapperAt e.geometry (size os _) 678 ⟨.jmp (.rel 625),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp3
  all_goals try rfl

def writeOp4 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+16) s.regs.rdx,rip := s.rip+4}

theorem writeOpStep4 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 689) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 16}) (.reg .rdx),4⟩] s (writeOp4 s) := by
  apply wrapperAt e.geometry (size os _) 689 ⟨.mov .q (.mem {base := some .rbp, disp := 16}) (.reg .rdx),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp4
  all_goals try rfl

def writeOp5 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+610)

theorem writeOpStep5 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 693) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 610),5⟩] s (writeOp5 s) := by
  apply wrapperAt e.geometry (size os _) 693 ⟨.jmp (.rel 610),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp5
  all_goals try rfl

def writeOp6 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+24) s.regs.rdx,rip := s.rip+4}

theorem writeOpStep6 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 704) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.reg .rdx),4⟩] s (writeOp6 s) := by
  apply wrapperAt e.geometry (size os _) 704 ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.reg .rdx),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp6
  all_goals try rfl

def writeOp7 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+595)

theorem writeOpStep7 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 708) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 595),5⟩] s (writeOp7 s) := by
  apply wrapperAt e.geometry (size os _) 708 ⟨.jmp (.rel 595),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp7
  all_goals try rfl

def writeOp8 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+32) s.regs.rdx,rip := s.rip+4}

theorem writeOpStep8 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 719) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 32}) (.reg .rdx),4⟩] s (writeOp8 s) := by
  apply wrapperAt e.geometry (size os _) 719 ⟨.mov .q (.mem {base := some .rbp, disp := 32}) (.reg .rdx),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp8
  all_goals try rfl

def writeOp9 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+580)

theorem writeOpStep9 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 723) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 580),5⟩] s (writeOp9 s) := by
  apply wrapperAt e.geometry (size os _) 723 ⟨.jmp (.rel 580),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp9
  all_goals try rfl

def writeOp10 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+40) s.regs.rdx,rip := s.rip+4}

theorem writeOpStep10 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 753) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 40}) (.reg .rdx),4⟩] s (writeOp10 s) := by
  apply wrapperAt e.geometry (size os _) 753 ⟨.mov .q (.mem {base := some .rbp, disp := 40}) (.reg .rdx),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp10
  all_goals try rfl

def writeOp11 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+546)

theorem writeOpStep11 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 757) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 546),5⟩] s (writeOp11 s) := by
  apply wrapperAt e.geometry (size os _) 757 ⟨.jmp (.rel 546),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp11
  all_goals try rfl

def writeOp12 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+48) s.regs.rdx,rip := s.rip+4}

theorem writeOpStep12 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 808) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 48}) (.reg .rdx),4⟩] s (writeOp12 s) := by
  apply wrapperAt e.geometry (size os _) 808 ⟨.mov .q (.mem {base := some .rbp, disp := 48}) (.reg .rdx),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp12
  all_goals try rfl

def writeOp13 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+491)

theorem writeOpStep13 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 812) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 491),5⟩] s (writeOp13 s) := by
  apply wrapperAt e.geometry (size os _) 812 ⟨.jmp (.rel 491),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp13
  all_goals try rfl

def writeOp14 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+56) s.regs.rdx,rip := s.rip+4}

theorem writeOpStep14 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 843) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 56}) (.reg .rdx),4⟩] s (writeOp14 s) := by
  apply wrapperAt e.geometry (size os _) 843 ⟨.mov .q (.mem {base := some .rbp, disp := 56}) (.reg .rdx),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp14
  all_goals try rfl

def writeOp15 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+456)

theorem writeOpStep15 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 847) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 456),5⟩] s (writeOp15 s) := by
  apply wrapperAt e.geometry (size os _) 847 ⟨.jmp (.rel 456),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp15
  all_goals try rfl

def writeOp16 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+64) s.regs.rdx,rip := s.rip+4}

theorem writeOpStep16 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 872) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.mem {base := some .rbp, disp := 64}) (.reg .rdx),4⟩] s (writeOp16 s) := by
  apply wrapperAt e.geometry (size os _) 872 ⟨.mov .q (.mem {base := some .rbp, disp := 64}) (.reg .rdx),4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp16
  all_goals try rfl

def writeOp17 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+5+427)

theorem writeOpStep17 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 876) :
    Path engine os.profile a.b [observe s ⟨.jmp (.rel 427),5⟩] s (writeOp17 s) := by
  apply wrapperAt e.geometry (size os _) 876 ⟨.jmp (.rel 427),5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar writeOp17
  all_goals try rfl

end Quic.TPRead.X86_64
