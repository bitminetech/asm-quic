import Proofs.QuicStreamOutIndexReplay
import Proofs.QuicStreamOutAccess

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subinside submem subvalid)
open Quic.HeapAlloc.Registered (offset_in)

variable {p : Profile} {b : Buffers}

theorem regionByte {r : Region} (v : r.Valid) {i : Nat} (h : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) :=
  offset_in v (show inside r r.base r.size from ⟨Nat.le_refl _,Nat.le_refl _⟩) h

theorem Geometry.indexImmutable (g : Geometry p b) (img : IndexRegion p b)
    {v : Address} (code : (indexText p b).Contains v) : ¬ Writable p b v := by
  rintro (⟨r,mem,hit⟩|hit|hit|hit|hit)
  · exact img.state v (submem (g.changedInside mem) hit) code
  · exact img.record v hit code
  · exact img.wire v hit code
  · exact img.counts v hit code
  · exact img.stack v (submem (Geometry.scratchStack p b) hit) code

theorem Geometry.indexInputRead (g : Geometry p b) :
    inside (b.stack p) (indexInput p b) 8 :=
  subinside (Geometry.scratchStack p b) g.indexCells.1

theorem Geometry.indexWrite (g : Geometry p b) : writes p b (indexOutput p b) 8 :=
  .inr (.inr (.inr (.inr g.indexCells.2.1)))

theorem Geometry.indexImageApart (g : Geometry p b) (img : IndexRegion p b)
    {i j : Nat} (hi : i < StreamIndex.Registered.fetchExtent p) (hj : j < 8) :
    b.child .index + BitVec.ofNat 64 i ≠ indexOutput p b + BitVec.ofNat 64 j := by
  intro eq
  have live : (indexText p b).Contains (b.child .index + BitVec.ofNat 64 i) :=
    regionByte img.valid hi
  rw [eq] at live
  exact g.indexImmutable img live (g.writeByte g.indexWrite hj)

theorem Geometry.returnSlot (g : Geometry p b) (st : p.stack = 8) :
    inside (b.scratch p) (childSP p b) 8 ∧
      (childSP p b).toNat + 8 ≤ (b.fp p).toNat := by
  have h := g.below
  have := g.fp_nat
  simp only [inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
  unfold writable depth at *
  rw [st] at *
  constructor
  · exact ⟨by omega,by omega⟩
  · omega

theorem Geometry.returnApart (g : Geometry p b) (st : p.stack = 8)
    {i j : Nat} (hi : i < 8) (hj : j < 8) :
    childSP p b + BitVec.ofNat 64 i ≠ indexOutput p b + BitVec.ofNat 64 j := by
  intro eq
  obtain ⟨slot,below⟩ := g.returnSlot st
  have first := regionByte (subvalid g.scratch slot) hi
  have last := regionByte (subvalid g.scratch g.indexCells.2.1) hj
  simp only [Region.Contains] at first last
  rw [eq] at first
  have := g.indexCells.2.2.2
  omega

end Quic.StreamOut.Registered
