import Proofs.QuicTPReadStack
import Proofs.QuicTPReadOperands

namespace Quic.TPRead.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid subinside submem)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.Put24.Contract (Profile)
open Quic.Vget (AlignedExtent Apart relativeAddress)

/-- The decoder's 48 bytes are followed by 16 bytes for comparison
    results and copy counts. The staged limits start immediately after. -/
def Buffers.slot (b : Buffers) (p : Profile) : Address :=
  b.fp p + BitVec.ofNat 64 (stageOffset p - 64)

variable {p : Profile} {b : Buffers}

theorem regionApart {a c : Address} {n m : Nat}
    (l : (Region.mk a n).Valid) (r : (Region.mk c m).Valid)
    (sep : (Region.mk a n).Disjoint ⟨c,m⟩) : Apart a n c m := by
  intro i hi j hj eq
  have left : (relativeAddress a i).toNat = a.toNat + i :=
    Copy.address_toNat a i (by unfold Region.Valid at l; dsimp at l; omega)
  have right : (relativeAddress c j).toNat = c.toNat + j :=
    Copy.address_toNat c j (by unfold Region.Valid at r; dsimp at r; omega)
  rw [← eq] at right
  apply sep (relativeAddress a i) <;> simp only [Region.Contains] <;> omega

namespace Geometry

variable (g : Geometry p b)
include g

theorem slotWritable : inside (b.scratch p) (b.slot p) 64 :=
  g.frameWord (by cases p <;> decide) (by decide)

theorem slotValid : (Region.mk (b.slot p) 64).Valid := subvalid g.scratch g.slotWritable

theorem slot_nat : (b.slot p).toNat + 64 = (b.stage p).toNat := by
  have h : stageOffset p - 64 + 64 ≤ frame p := by cases p <;> decide
  have eq := offset_nat g.frameValid h (by decide)
  change (b.slot p).toNat = (b.fp p).toNat + (stageOffset p - 64) at eq
  rw [eq,g.stage_nat]
  cases p <;> simp only [stageOffset] <;> omega

theorem slot_aligned : (b.slot p).toNat % 16 = 0 := by
  have := g.slot_nat
  have := g.stage_aligned
  omega

theorem slot_disjoint : (Region.mk (b.slot p) 64).Disjoint ⟨b.stage p,88⟩ := by
  intro v l r
  have := g.slot_nat
  simp only [Region.Contains] at l r
  omega

theorem slot_part {i n : Nat} (lo : i < 64) (fits : i+n ≤ 64) :
    inside (b.scratch p) (relativeAddress (b.slot p) i) n ∧
      (relativeAddress (b.slot p) i).toNat = (b.slot p).toNat + i := by
  have ok := g.slotValid
  simp only [Region.Valid] at ok
  have addr : (relativeAddress (b.slot p) i).toNat = (b.slot p).toNat + i :=
    Copy.address_toNat _ i (by omega)
  refine ⟨subinside g.slotWritable ?_,addr⟩
  simp only [inside,addr]
  omega

theorem decoder {n : Nat} (bound : n ≤ 8) :
    let arg := b.slot p
    AlignedExtent arg n ∧ AlignedExtent (arg+8) 8 ∧ AlignedExtent (arg+16) 16 ∧
    (Region.mk arg n).Disjoint ⟨arg+16,16⟩ ∧
    (Region.mk (arg+8) 8).Disjoint ⟨arg+16,16⟩ ∧
    Apart (arg+16) 16 arg n ∧ Apart (arg+16) 16 (arg+8) 8 := by
  let a := b.slot p
  have add8 : (a + 8).toNat = a.toNat + 8 :=
    (g.slot_part (i := 8) (n := 8) (by decide) (by decide)).2
  have add16 : (a + 16).toNat = a.toNat + 16 :=
    (g.slot_part (i := 16) (n := 16) (by decide) (by decide)).2
  have al : a.toNat % 16 = 0 := g.slot_aligned
  have fit : a.toNat + 64 ≤ 2^64 := g.slotValid
  have arg : AlignedExtent a n := by simp only [AlignedExtent,Region.Valid]; omega
  have count : AlignedExtent (a+8) 8 := by simp only [AlignedExtent,Region.Valid]; omega
  have out : AlignedExtent (a+16) 16 := by simp only [AlignedExtent,Region.Valid]; omega
  have first : (Region.mk a n).Disjoint ⟨a+16,16⟩ := by
    intro v l r; simp only [Region.Contains] at l r; omega
  have second : (Region.mk (a+8) 8).Disjoint ⟨a+16,16⟩ := by
    intro v l r; simp only [Region.Contains] at l r; omega
  exact ⟨arg,count,out,first,second,
    regionApart out.2 arg.2 (fun v x y => first v y x),
    regionApart out.2 count.2 (fun v x y => second v y x)⟩

theorem decoderOutput :
    inside (b.scratch p) (b.slot p + 16) 16 :=
  (g.slot_part (i := 16) (n := 16) (by decide) (by decide)).1

theorem decoderCode {base : Address} {n : Nat} (valid : (Region.mk base n).Valid)
    (separate : (b.stack p).Disjoint ⟨base,n⟩) :
    Apart (b.slot p + 16) 16 base n ∧
      (Region.mk base n).Disjoint ⟨b.slot p + 16,16⟩ := by
  have apart : (Region.mk (b.slot p + 16) 16).Disjoint ⟨base,n⟩ := by
    intro v h
    exact separate v (submem (scratchStack p b) (submem g.decoderOutput h))
  exact ⟨regionApart (subvalid g.scratch g.decoderOutput) valid apart,fun v x y => apart v y x⟩

theorem decoderReturn (x86 : p.stack = 8) :
    AlignedExtent (b.stackBase p) 8 ∧ Apart (b.slot p + 16) 16 (b.stackBase p) 8 := by
  have align := g.child_aligned
  have low := g.below
  have addr := g.child_nat
  have fp := g.fp_nat
  have eq := g.slot_nat
  have stage := g.stage_nat
  have min : 64 ≤ stageOffset p := by cases p <;> decide
  unfold writable at low
  have valid : AlignedExtent (b.stackBase p) 8 := by
    simp only [AlignedExtent,Region.Valid]
    omega
  refine ⟨valid,regionApart (subvalid g.scratch g.decoderOutput) valid.2 ?_⟩
  have inc : (b.slot p + 16).toNat = (b.slot p).toNat + 16 :=
    (g.slot_part (i := 16) (n := 16) (by decide) (by decide)).2
  intro v l r
  simp only [Region.Contains] at l r
  omega

end Geometry
end Quic.TPRead.Registered
