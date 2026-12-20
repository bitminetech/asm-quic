import Proofs.QuicOnClientHelloPair
import Proofs.QuicOnClientHelloNested

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem subinside subvalid)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.Rd16 (relativeAddress AlignedExtent Apart)

variable {p : Profile} {b : Buffers} {i n : Nat}

theorem regionApart {a c : Address} {m : Nat}
    (l : (Region.mk a n).Valid) (r : (Region.mk c m).Valid)
    (sep : (Region.mk a n).Disjoint ⟨c,m⟩) : Apart a n c m := by
  intro i hi j hj eq
  have left : (a + BitVec.ofNat 64 i).toNat = a.toNat + i :=
    offset_nat l (w := 1) hi (by decide)
  have right : (c + BitVec.ofNat 64 j).toNat = c.toNat + j :=
    offset_nat r (w := 1) hj (by decide)
  rw [← eq] at right
  apply sep (a + BitVec.ofNat 64 i) <;> simp only [Region.Contains] <;> omega

theorem slot_address (p : Profile) (b : Buffers) (i : Nat) :
    relativeAddress (slot p b 0) i = slot p b i := by
  simp only [relativeAddress,slot,cell,Nat.add_zero,BitVec.ofNat_add,BitVec.add_assoc]

namespace Geometry
variable (g : Geometry p b)
include g

theorem slotNat (ok : i < 32 + p.stack) :
    (slot p b i).toNat = (b.fp p).toNat + (decoderOffset p + i) := by
  have := decoderFit p
  unfold decoderEnd at this
  exact g.pos (i := decoderOffset p + i) (by omega)

theorem slotValid (fit : i + n ≤ 32 + p.stack) (pos : 0 < n) :
    (Region.mk (slot p b i) n).Valid :=
  subvalid g.scratch (g.slotInside fit pos)

theorem slotAligned (ok : i < 32 + p.stack) (align : i % 8 = 0) :
    (slot p b i).toNat % 8 = 0 := by
  have := g.fp_aligned
  have dec : decoderOffset p % 8 = 0 := by cases p <;> decide
  rw [g.slotNat ok]
  omega

theorem decoder :
    AlignedExtent (slot p b 0) 2 ∧ AlignedExtent (slot p b 8) 8 ∧
    AlignedExtent (slot p b 16) 8 ∧ Apart (slot p b 16) 8 (slot p b 0) 2 ∧
    Apart (slot p b 16) 8 (slot p b 8) 8 := by
  have arg := g.slotValid (i := 0) (n := 2) (by omega) (by decide)
  have cap := g.slotValid (i := 8) (n := 8) (by omega) (by decide)
  have out := g.slotValid (i := 16) (n := 8) (by omega) (by decide)
  refine ⟨⟨g.slotAligned (by omega) (by decide),arg⟩,⟨g.slotAligned (by omega) (by decide),cap⟩,
    ⟨g.slotAligned (by omega) (by decide),out⟩,regionApart out arg ?_,regionApart out cap ?_⟩
  all_goals
    intro v left right
    simp only [Region.Contains,g.slotNat (i := 16) (by omega),g.slotNat (i := 8) (by omega),
      g.slotNat (i := 0) (by omega)] at left right
    omega

theorem decoderCode {base : Address} (valid : (Region.mk base n).Valid)
    (separate : (b.stack p).Disjoint ⟨base,n⟩) :
    Apart (slot p b 16) 8 base n := by
  refine regionApart g.decoder.2.2.1.2 valid ?_
  intro v h
  exact separate v (submem (scratchStack p b) (submem (g.slotInside (i := 16) (by omega) (by decide)) h))

theorem retSlot (x86 : p.stack = 8) :
    inside (b.scratch p) (b.fp p - 8) 8 ∧
    (b.fp p - 8).toNat + 8 = (b.fp p).toNat ∧ (b.fp p - 8).toNat % 16 = 8 := by
  have lo := g.below
  have fp := g.fp_nat
  have sp := g.stack_nat
  have align := g.fp_aligned
  have bound : 8 ≤ depth p := by unfold depth;omega
  unfold writable at *
  have eq : (b.fp p - 8).toNat = (b.fp p).toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 8 ≤ _; omega)]
    rfl
  simp only [inside,Buffers.scratch,writable]
  omega

theorem decoderReturn (x86 : p.stack = 8) :
    AlignedExtent (b.fp p - 8) 8 ∧ Apart (slot p b 16) 8 (b.fp p - 8) 8 ∧
    (Region.mk (b.fp p - 8) 9).Valid := by
  obtain ⟨insideSlot,addr,align⟩ := g.retSlot x86
  have valid := subvalid g.scratch insideSlot
  have loc := g.slotNat (i := 16) (by omega)
  refine ⟨⟨by omega,valid⟩,regionApart g.decoder.2.2.1.2 valid ?_,?_⟩
  · intro v left right
    simp only [Region.Contains] at left right
    omega
  · simp only [Region.Valid]
    omega

end Geometry
end Quic.OnClientHello.Registered
