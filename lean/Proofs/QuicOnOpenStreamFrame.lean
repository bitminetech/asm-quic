import Proofs.QuicOnOpenStreamSpace

namespace Quic.OnOpenStream.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

def requestAt : Profile → Nat
  | .linuxRV => 80
  | .linuxX86 | .macosX86 | .windowsX86 => 8
  | _ => 64

def locatorAt (p : Profile) := if p = .linuxRV then 112 else requestAt p

def argAt : Profile → Nat
  | .linuxRV => 128
  | .linuxX86 | .macosX86 | .windowsX86 => 32
  | _ => 112

theorem request_eq (b : Buffers) (p : Profile) :
    b.request p = b.fp p + BitVec.ofNat 64 (requestAt p) := by cases p <;> rfl

theorem locator_eq (b : Buffers) (p : Profile) :
    b.locator p = b.fp p + BitVec.ofNat 64 (locatorAt p) := by cases p <;> rfl

theorem arg_eq (b : Buffers) (p : Profile) :
    b.appendArg p = b.fp p + BitVec.ofNat 64 (argAt p) := by cases p <;> rfl

theorem output_eq (b : Buffers) (p : Profile) :
    b.output p = b.fp p + BitVec.ofNat 64 (argAt p + 16) := by
  unfold Buffers.output
  rw [arg_eq, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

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

theorem request : inside (b.scratch p) (b.request p) 24 ∧
    (b.request p).toNat = (b.fp p).toNat + (requestAt p) ∧ (b.request p).toNat % 8 = 0 :=
  g.slot (request_eq b p) (by cases p <;> decide) (by decide) (by cases p <;> decide)

theorem locator : inside (b.scratch p) (b.locator p) 8 ∧
    (b.locator p).toNat = (b.fp p).toNat + (locatorAt p) ∧ (b.locator p).toNat % 8 = 0 :=
  g.slot (locator_eq b p) (by cases p <;> decide) (by decide) (by cases p <;> decide)

theorem arg : inside (b.scratch p) (b.appendArg p) 16 ∧
    (b.appendArg p).toNat = (b.fp p).toNat + (argAt p) ∧ (b.appendArg p).toNat % 8 = 0 :=
  g.slot (arg_eq b p) (by cases p <;> decide) (by decide) (by cases p <;> decide)

theorem output : inside (b.scratch p) (b.output p) 8 ∧
    (b.output p).toNat = (b.fp p).toNat + (argAt p + 16) ∧ (b.output p).toNat % 8 = 0 :=
  g.slot (output_eq b p) (by cases p <;> decide) (by decide) (by cases p <;> decide)

theorem nested : inside (b.scratch p) (b.childSP p) p.stack := by
  have := g.fp_nat
  have := g.child_nat
  have := g.stack_nat
  have := g.below
  simp only [inside, Buffers.scratch, writable] at *
  omega

theorem newLow : ((b.newBuffers p).stackBase p).toNat = (b.stackBase p).toNat := by
  have := g.below
  have := g.fp_nat
  have := g.child_nat
  rw [g.stack_nat]
  unfold StreamNew.Registered.Buffers.stackBase
  change (b.childSP p - BitVec.ofNat 64 _).toNat = _
  unfold writable at *
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem newStack : inside (b.scratch p) ((b.newBuffers p).stackBase p)
    (StreamNew.Registered.stackWritable p + p.stack) := by
  simp only [inside, g.newLow, Buffers.scratch, writable]
  omega

theorem low : (b.connBuffers p).low.toNat = (b.childSP p).toNat - Lookup.owned p := by
  have := g.below
  have := g.fp_nat
  have := g.child_nat
  have ok : Lookup.owned p ≤ StreamNew.Registered.stackWritable p := by cases p <;> decide
  change (b.childSP p - BitVec.ofNat 64 (Lookup.owned p)).toNat = _
  unfold writable at *
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem lookupStack : inside (b.scratch p) (b.connBuffers p).low (Lookup.owned p + p.stack) ∧
    (b.connBuffers p).low.toNat + Lookup.owned p = (b.childSP p).toNat ∧
    (b.connBuffers p).low.toNat % 16 = p.stack := by
  have := g.below
  have := g.fp_nat
  have := g.child_nat
  have := g.child_aligned
  have := g.stack_nat
  have := g.low
  have ok : Lookup.owned p ≤ StreamNew.Registered.stackWritable p := by cases p <;> decide
  have align : Lookup.owned p % 16 = 0 := by cases p <;> decide
  simp only [inside, Buffers.scratch, writable] at *
  omega

end Geometry

end Quic.OnOpenStream.Registered
