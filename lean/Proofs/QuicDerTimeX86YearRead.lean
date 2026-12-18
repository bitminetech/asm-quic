import Proofs.QuicDerTimeX86Compare

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure YearReg (a : Invocation os) (s : Cpu) (n : Nat) (y : Address) (off : Nat) : Prop where
  fields : FieldsAt a s n off
  tag : s.regs.r13 = BitVec.ofNat 64 a.input.tag.toNat
  year : s.regs.rbp = y

variable {n : Nat} {y : Address}

def yearReadLog (b : Buffers) : List Event :=
  [⟨b.entry + 166,5,[(.read,frameBase b+16,8)]⟩]

theorem yearRead (e : Loaded load a) (it : Iteration a s n 6 166) :
    ∃ t, Runs a (yearReadLog a.b) s t ∧ YearReg a t n (value a.input n 0) 171 := by
  have addr : frameBase a.b + 16 = a.b.field os.profile 0 := (fieldPlace a 0).symm
  have h : FieldsAt a s n 166 := ⟨⟨it.atPC,it.stack,it.bank,it.cursor.ambient⟩,it.parsed⟩
  have path := site44 e it.atPC
  simp only [observe,it.atPC.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,
    show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
    Bool.false_eq_true,if_false,it.stack] at path
  refine ⟨_,path,⟨⟨⟨?_,it.atPC.live,it.atPC.frame⟩,it.stack,it.bank,it.cursor.ambient⟩,it.parsed⟩,it.cursor.tag,?_⟩
  · change s.rip + 5 = _
    rw [it.atPC.pc,BitVec.add_assoc];rfl
  · change s.mem.readSize .q (s.regs.rsp+16) = _
    rw [it.stack,addr]
    exact h.read e 0 (by decide)

theorem yearReadScope (e : Loaded load a) :
    Scoped os.profile a.b (yearReadLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  have addr : frameBase a.b + 16 = a.b.field os.profile 0 := (fieldPlace a 0).symm
  have rd : inside (a.b.stack os.profile) (frameBase a.b + 16) 8 := by
    rw [addr];exact g.fieldInside (by decide)
  refine Scoped.cons (g.observed (d := 166) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b + 16,8) from .inr (.inr rd)))) ?_
  exact Scoped.empty

end Quic.DerTime.X86_64
