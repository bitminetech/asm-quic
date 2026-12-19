import Proofs.QuicTPReadX86TokenBranch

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

def tokenSite (os : OS) : Site os.profile := ⟨4,by cases os <;> decide⟩

def tokenOffset : Nat := 1034
def tokenDistance : BitVec 64 := -25183

theorem copyPresent (os : OS) : used os.profile .copy := by
  unfold used
  cases os <;> decide +kernel

theorem copyTarget (e : Loaded l a) :
    a.b.entry + BitVec.ofNat 64 (tokenOffset) + 5 + tokenDistance =
      a.b.child .copy := by
  have delta : (callSite (tokenSite os)).entry - (linkMap os.profile).entry =
      BitVec.ofNat 64 (tokenOffset) + 5 + tokenDistance := by cases os <;> rfl
  have child := e.located.child (tokenSite os)
  rw [show (callSite (tokenSite os)).kind = .copy by cases os <;> rfl] at child
  rw [child,(a.calls (tokenSite os)).entryIdentity,(e.link _).1,(e.link _).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.add_assoc (BitVec.ofNat 64 (tokenOffset))]
  exact slide _ _ _ _ delta

def copyResume (b : Buffers) := b.entry + BitVec.ofNat 64 (tokenOffset + 5)

theorem copyResumeAddress (e : Loaded l a) :
    continuation (a.calls (tokenSite os)) = copyResume a.b := by
  have off : (callSite (tokenSite os)).edge.site + BitVec.ofNat 64 (os.profile : Profile).callLength =
      (linkMap os.profile).entry + BitVec.ofNat 64 (tokenOffset + 5) := by cases os <;> rfl
  have swap (x s d : Address) : x+s+d = x+d+s := by
    rw [BitVec.add_assoc,BitVec.add_comm s,← BitVec.add_assoc]
  rw [continuation,(a.calls (tokenSite os)).callIdentity,(e.link _).2.1,(e.link _).2.2,
    copyResume,e.located.entry,l.entryIdentity,e.incoming.1,swap,off,swap]

set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def callToken (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+tokenDistance}

theorem copyStep (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (tokenOffset))
    (dest : canonical (a.b.child .copy) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (callToken s) := by
  have canon : canonical (s.rip+5+tokenDistance) = true := by rw [pc,copyTarget e];exact dest
  have stepEq : step ⟨.call (.rel (tokenDistance)),5⟩ s = callToken s := by
    clear pc
    evaluateScalar callToken
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) (tokenOffset) ⟨.call (.rel (tokenDistance)),5⟩
    (by decide) (Framed.text e f).wrapper pc live
    (by decide +kernel) stepEq (.nil _)

end Quic.TPRead.X86_64
