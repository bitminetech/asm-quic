import Proofs.QuicOnStreamWriteSpace

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

def locatorAt : Profile → Nat
  | .linuxRV => 80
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
  cases p <;> simp [Buffers.error, Buffers.output, Buffers.request, Buffers.locator,
    Profile.stack, locatorAt, BitVec.add_assoc]

theorem locator : inside (b.scratch p) (b.locator p) 8 ∧
    (b.locator p).toNat = (b.fp p).toNat + (locatorAt p) ∧ (b.locator p).toNat % 8 = 0 :=
  g.slot (locator_eq b p) (by cases p <;> decide) (by decide) (by cases p <;> decide)

def errorAt : Profile → Nat
  | .linuxRV => 88
  | .linuxX86 | .macosX86 | .windowsX86 => 0
  | _ => 72

omit g in
theorem error_eq (b : Buffers) (p : Profile) :
    b.error p = b.fp p + BitVec.ofNat 64 (errorAt p) := by
  cases p <;> simp [Buffers.error, Buffers.output, Buffers.request, Buffers.locator,
    Profile.stack, errorAt, BitVec.add_assoc]

theorem error : inside (b.scratch p) (b.error p) 8 ∧
    (b.error p).toNat = (b.fp p).toNat + (errorAt p) ∧ (b.error p).toNat % 8 = 0 :=
  g.slot (error_eq b p) (by cases p <;> decide) (by decide) (by cases p <;> decide)

def requestAt : Profile → Nat
  | .linuxRV => 96
  | .linuxX86 | .macosX86 | .windowsX86 => 16
  | _ => 80

omit g in
theorem request_eq (b : Buffers) (p : Profile) :
    b.request p = b.fp p + BitVec.ofNat 64 (requestAt p) := by
  cases p <;> simp [Buffers.error, Buffers.output, Buffers.request, Buffers.locator,
    Profile.stack, requestAt, BitVec.add_assoc]

theorem request : inside (b.scratch p) (b.request p) 8 ∧
    (b.request p).toNat = (b.fp p).toNat + (requestAt p) ∧ (b.request p).toNat % 8 = 0 :=
  g.slot (request_eq b p) (by cases p <;> decide) (by decide) (by cases p <;> decide)

def outputAt : Profile → Nat
  | .linuxRV => 104
  | .linuxX86 | .macosX86 | .windowsX86 => 24
  | _ => 88

omit g in
theorem output_eq (b : Buffers) (p : Profile) :
    b.output p = b.fp p + BitVec.ofNat 64 (outputAt p) := by
  cases p <;> simp [Buffers.error, Buffers.output, Buffers.request, Buffers.locator,
    Profile.stack, outputAt, BitVec.add_assoc]

theorem output : inside (b.scratch p) (b.output p) 8 ∧
    (b.output p).toNat = (b.fp p).toNat + (outputAt p) ∧ (b.output p).toNat % 8 = 0 :=
  g.slot (output_eq b p) (by cases p <;> decide) (by decide) (by cases p <;> decide)

theorem nested : inside (b.scratch p) (b.childSP p) p.stack := by
  have := g.fp_nat
  have := g.child_nat
  have := g.stack_nat
  have := g.below
  simp only [inside, Buffers.scratch, writable] at *
  omega

theorem low : (b.lookupBuffers p).low.toNat = (b.childSP p).toNat - Lookup.owned p := by
  have := g.below
  have := g.fp_nat
  have := g.child_nat
  have ok : Lookup.owned p ≤ StreamDrop.Registered.stackWritable p := by cases p <;> decide
  change (b.childSP p - BitVec.ofNat 64 (Lookup.owned p)).toNat = _
  unfold writable at *
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem lookupStack : inside (b.scratch p) (b.lookupBuffers p).low (Lookup.owned p + p.stack) ∧
    (b.lookupBuffers p).low.toNat + Lookup.owned p = (b.childSP p).toNat ∧
    (b.lookupBuffers p).low.toNat % 16 = p.stack := by
  have := g.below
  have := g.fp_nat
  have := g.child_nat
  have := g.child_aligned
  have := g.stack_nat
  have := g.low
  have ok : Lookup.owned p ≤ StreamDrop.Registered.stackWritable p := by cases p <;> decide
  have align : Lookup.owned p % 16 = 0 := by cases p <;> decide
  simp only [inside, Buffers.scratch, writable] at *
  omega

end Geometry

end Quic.OnStreamWrite.Registered
