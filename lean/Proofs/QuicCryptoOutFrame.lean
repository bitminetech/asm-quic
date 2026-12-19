import Proofs.QuicCryptoOutStack

namespace Quic.CryptoOut.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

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

def requestAt : Profile → Nat
  | .linuxRV => 112
  | .linuxX86 | .macosX86 | .windowsX86 => 16
  | _ => 96

omit g in
theorem request_eq (b : Buffers) (p : Profile) :
    b.allocRequest p = b.fp p + BitVec.ofNat 64 (requestAt p) := by
  cases p <;> simp [Buffers.allocRequest, requestAt]

theorem request : inside (b.scratch p) (b.allocRequest p) 8 ∧
    (b.allocRequest p).toNat = (b.fp p).toNat + (requestAt p) ∧ (b.allocRequest p).toNat % 8 = 0 :=
  g.slot (request_eq b p) (by cases p <;> decide) (by decide) (by cases p <;> decide)

def outputAt : Profile → Nat
  | .linuxRV => 120
  | .linuxX86 | .macosX86 | .windowsX86 => 24
  | _ => 104

omit g in
theorem output_eq (b : Buffers) (p : Profile) :
    (b.allocRequest p + 8) = b.fp p + BitVec.ofNat 64 (outputAt p) := by
  cases p <;> simp [Buffers.allocRequest, outputAt, BitVec.add_assoc]

theorem output : inside (b.scratch p) ((b.allocRequest p + 8)) 8 ∧
    ((b.allocRequest p + 8)).toNat = (b.fp p).toNat + (outputAt p) ∧ ((b.allocRequest p + 8)).toNat % 8 = 0 :=
  g.slot (output_eq b p) (by cases p <;> decide) (by decide) (by cases p <;> decide)

theorem descriptor : inside (b.scratch p) (b.descriptor p) 16 ∧
    (b.descriptor p).toNat % 8 = 0 := by
  let off := match p with
    | .linuxRV => 112
    | .linuxX86 | .macosX86 | .windowsX86 => 0
    | _ => 96
  have eq : b.descriptor p = b.fp p + BitVec.ofNat 64 off := by cases p <;> rfl
  have h := g.slot (n := 16) eq (by unfold off; cases p <;> decide)
    (by decide) (by unfold off; cases p <;> decide)
  exact ⟨h.1, h.2.2⟩

theorem nested : inside (b.scratch p) (b.childSP p) p.stack := by
  have := g.fp_nat
  have := g.child_nat
  have := g.stack_nat
  have := g.below
  simp only [inside, Buffers.scratch, writable] at *
  omega

end Geometry
end Quic.CryptoOut.Registered
