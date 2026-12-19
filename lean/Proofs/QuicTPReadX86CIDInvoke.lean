import Proofs.QuicTPReadX86CIDInput
import Proofs.QuicTPReadCIDLeases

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

def cidSite (os : OS) (k : Identity) : Site os.profile :=
  ⟨match k with | .original => 3 | .initial => 5 | .retry => 6, by cases os <;> cases k <;> decide⟩

def cidOffset : Identity → Nat
  | .original => 955
  | .initial => 1160
  | .retry => 1255

theorem afterPass (k : Identity) : passSite k + 19 = cidOffset k := by
  cases k <;> rfl

def cidDistance : Identity → BitVec 64
  | .original => -1008
  | .initial => -1213
  | .retry => -1308

theorem cidPresent (os : OS) : used os.profile .cid := by
  unfold used
  cases os <;> decide +kernel

theorem cidTarget (e : Loaded l a) (k : Identity) :
    a.b.entry + BitVec.ofNat 64 (cidOffset k) + 5 + cidDistance k =
      a.b.child .cid := by
  have delta : (callSite (cidSite os k)).entry - (linkMap os.profile).entry =
      BitVec.ofNat 64 (cidOffset k) + 5 + cidDistance k := by cases os <;> cases k <;> rfl
  have child := e.located.child (cidSite os k)
  rw [show (callSite (cidSite os k)).kind = .cid by cases os <;> cases k <;> rfl] at child
  rw [child,(a.calls (cidSite os k)).entryIdentity,(e.link _).1,(e.link _).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.add_assoc (BitVec.ofNat 64 (cidOffset k))]
  exact slide _ _ _ _ delta

def cidResume (k : Identity) (b : Buffers) := b.entry + BitVec.ofNat 64 (cidOffset k + 5)

theorem cidResumeAddress (e : Loaded l a) (k : Identity) :
    continuation (a.calls (cidSite os k)) = cidResume k a.b := by
  have off : (callSite (cidSite os k)).edge.site + BitVec.ofNat 64 (os.profile : Profile).callLength =
      (linkMap os.profile).entry + BitVec.ofNat 64 (cidOffset k + 5) := by cases os <;> cases k <;> rfl
  have swap (x s d : Address) : x+s+d = x+d+s := by
    rw [BitVec.add_assoc,BitVec.add_comm s,← BitVec.add_assoc]
  rw [continuation,(a.calls (cidSite os k)).callIdentity,(e.link _).2.1,(e.link _).2.2,
    cidResume,e.located.entry,l.entryIdentity,e.incoming.1,swap,off,swap]

set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def callCID (k : Identity) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+cidDistance k}

theorem cidStep (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (cidOffset k))
    (dest : canonical (a.b.child .cid) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (callCID k s) := by
  have canon : canonical (s.rip+5+cidDistance k) = true := by rw [pc,cidTarget e];exact dest
  have stepEq : step ⟨.call (.rel (cidDistance k)),5⟩ s = callCID k s := by
    clear pc
    evaluateScalar callCID
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) (cidOffset k) ⟨.call (.rel (cidDistance k)),5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live
    (by cases k <;> decide +kernel) stepEq (.nil _)

end Quic.TPRead.X86_64
