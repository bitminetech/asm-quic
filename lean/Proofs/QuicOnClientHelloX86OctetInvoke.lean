import Expected.QuicOnClientHelloByteDecoder
import Proofs.QuicOnClientHelloX86Truncated

namespace Quic.OnClientHello.X86_64.Octet
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

def wordOffset : ByteField → Nat
  | .session => 180
  | .methods => 537
  | .method => 625
  | .versions => 1156

def callOffset (k : ByteField) := wordOffset k + 35

def decoderSite (os : OS) (k : ByteField) : Site os.profile :=
  ⟨match k with | .session => 1 | .methods => 4 | .method => 5 | .versions => 9, by cases os <;> cases k <;> decide⟩

def distance : ByteField → BitVec 64
  | .session => -13244
  | .methods => -13601
  | .method => -13689
  | .versions => -14220

theorem decoderPresent (os : OS) : used os.profile .rd8 := by
  unfold used
  cases os <;> decide +kernel

theorem branchTarget (e : Loaded l a) (k : ByteField) :
    a.b.entry + BitVec.ofNat 64 (callOffset k) + 5 + distance k =
      a.b.child .rd8 := by
  have delta : (callSite (decoderSite os k)).entry - (linkMap os.profile).entry =
      BitVec.ofNat 64 (callOffset k) + 5 + distance k := by cases os <;> cases k <;> rfl
  have child := e.located.child (decoderSite os k)
  rw [show (callSite (decoderSite os k)).kind = .rd8 by cases os <;> cases k <;> rfl] at child
  rw [child,(a.calls (decoderSite os k)).entryIdentity,(e.link _).1,(e.link _).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.add_assoc (BitVec.ofNat 64 (callOffset k))]
  exact slide _ _ _ _ delta

def resume (k : ByteField) (b : Buffers) := b.entry + BitVec.ofNat 64 (callOffset k + 5)

theorem resumeAddress (e : Loaded l a) (k : ByteField) :
    continuation (a.calls (decoderSite os k)) = resume k a.b := by
  have off : (callSite (decoderSite os k)).edge.site + BitVec.ofNat 64 (os.profile : Profile).callLength =
      (linkMap os.profile).entry + BitVec.ofNat 64 (callOffset k + 5) := by cases os <;> cases k <;> rfl
  have swap (x s d : Address) : x+s+d = x+d+s := by
    rw [BitVec.add_assoc,BitVec.add_comm s,← BitVec.add_assoc]
  rw [continuation,(a.calls (decoderSite os k)).callIdentity,(e.link _).2.1,(e.link _).2.2,
    resume,e.located.entry,l.entryIdentity,e.incoming.1,swap,off,swap]

set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def callDecoder (k : ByteField) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+distance k}

theorem decoderStep (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (callOffset k))
    (dest : canonical (a.b.child .rd8) = true) :
    Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (callDecoder k s) := by
  have canon : canonical (s.rip+5+distance k) = true := by rw [pc,branchTarget e];exact dest
  have stepEq : step ⟨.call (.rel (distance k)),5⟩ s = callDecoder k s := by
    clear pc
    evaluateScalar callDecoder
    all_goals first | exact if_pos canon | (intro bad; exact False.elim (Bool.noConfusion (canon.symm.trans bad)))
  exact wrapperAt e.geometry (size os _) (callOffset k) ⟨.call (.rel (distance k)),5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live
    (by cases k <;> decide +kernel) stepEq (.nil _)

end Quic.OnClientHello.X86_64.Octet
