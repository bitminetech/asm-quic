import Proofs.QuicRecordSentSpace

namespace Quic.RecordSent.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

def locatorAt : Profile → Nat
  | .linuxRV => 112
  | .linuxX86 | .macosX86 | .windowsX86 => 8
  | _ => 64

namespace Geometry

theorem inStack (h : inside (b.scratch p) v n) : inside (b.stack p) v n :=
  subinside (scratchStack p b) h

variable (g : Geometry p b)
include g

theorem slot {d : Nat} (eq : v = b.fp p + BitVec.ofNat 64 d) (fit : d + n ≤ frame p)
    (pos : 0 < n) (align : d % 8 = 0) : inside (b.scratch p) v n ∧
    v.toNat = (b.fp p).toNat + d ∧ v.toNat % 8 = 0 := by
  subst v
  refine ⟨g.frameWord fit pos, offset_nat g.frameValid fit pos, ?_⟩
  have := g.fp_aligned
  have eq : (b.fp p + BitVec.ofNat 64 d).toNat = (b.fp p).toNat + d :=
    offset_nat g.frameValid fit pos
  omega

omit g in
theorem locator_eq (b : Buffers) (p : Profile) :
    b.locator p = b.fp p + BitVec.ofNat 64 (locatorAt p) := by
  cases p <;> simp [Buffers.length, Buffers.locator,
    Profile.stack, locatorAt, BitVec.add_assoc]

theorem locator : inside (b.scratch p) (b.locator p) 8 ∧
    (b.locator p).toNat = (b.fp p).toNat + (locatorAt p) ∧ (b.locator p).toNat % 8 = 0 :=
  g.slot (locator_eq b p) (by cases p <;> decide) (by decide) (by cases p <;> decide)

def lengthAt : Profile → Nat
  | .linuxRV => 120
  | .linuxX86 | .macosX86 | .windowsX86 => 16
  | _ => 72

omit g in
theorem length_eq (b : Buffers) (p : Profile) :
    b.length p = b.fp p + BitVec.ofNat 64 (lengthAt p) := by
  cases p <;> simp [Buffers.length, Buffers.locator,
    Profile.stack, lengthAt, BitVec.add_assoc]

theorem length : inside (b.scratch p) (b.length p) 8 ∧
    (b.length p).toNat = (b.fp p).toNat + (lengthAt p) ∧ (b.length p).toNat % 8 = 0 :=
  g.slot (length_eq b p) (by cases p <;> decide) (by decide) (by cases p <;> decide)

theorem nested : inside (b.scratch p) (b.childSP p) p.stack := by
  have := g.fp_nat
  have := g.child_nat
  have := g.stack_nat
  have := g.below
  simp only [inside, Buffers.scratch, writable] at *
  omega

end Geometry

end Quic.RecordSent.Registered
