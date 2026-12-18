import Proofs.QuicDerTimeARM64Compare

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure YearReg (a : Invocation os) (s : State) (n : Nat) (y : Address) (off : Nat) : Prop where
  fields : FieldsAt a s n off
  tag : reg s 23 = BitVec.ofNat 64 a.input.tag.toNat
  year : reg s 20 = y

variable {n : Nat} {y : Address}

def yearReadLog (b : Buffers) : List Event :=
  [⟨b.entry + 196,4,[(.read,frameBase b+112,8)]⟩]

theorem yearRead (e : Loaded load a) (it : Iteration a s n 6 196) :
    ∃ t, Runs a (yearReadLog a.b) s t ∧ YearReg a t n (value a.input n 0) 200 := by
  have addr : frameBase a.b + 112 = a.b.field os.profile 0 := (fieldPlace a 0).symm
  have h : FieldsAt a s n 196 :=
    ⟨⟨it.atPC,it.stack,it.bank,it.cursor.out,it.cursor.vector,it.cursor.thread,it.cursor.fpsr,it.cursor.reserved⟩,it.parsed⟩
  have rd : s.mem.canRead (s.sp+112) 8 = true := by
    rw [it.stack,addr]
    exact Framed.read e it.atPC.frame _ _ (.inr (.inr (e.geometry.fieldInside (by decide))))
  have path := site49 e it.atPC (aligned_sp e it.stack) rd
  simp only [observe,it.stack] at path
  refine ⟨_,path,⟨⟨⟨?_,it.atPC.live,it.atPC.frame⟩,it.stack,it.bank,it.cursor.out,it.cursor.vector,
    it.cursor.thread,it.cursor.fpsr,it.cursor.reserved⟩,it.parsed⟩,it.cursor.tag,?_⟩
  · change s.pc + 4 = _
    rw [it.atPC.pc,BitVec.add_assoc];rfl
  · change s.mem.read64 (s.sp+112) = _
    rw [it.stack,addr]
    exact h.read e 0 (by decide)

theorem yearReadScope (e : Loaded load a) :
    Scoped os.profile a.b (yearReadLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  have addr : frameBase a.b + 112 = a.b.field os.profile 0 := (fieldPlace a 0).symm
  have rd : inside (a.b.stack os.profile) (frameBase a.b + 112) 8 := by
    rw [addr];exact g.fieldInside (by decide)
  refine Scoped.cons (g.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b + 112,8) from .inr (.inr rd)))) ?_
  exact Scoped.empty

end Quic.DerTime.ARM64
