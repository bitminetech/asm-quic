import Proofs.QuicStreamFreeView

namespace Quic.StreamFree.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)

def Spill (base : Address) (values : List Address) (mem : Bytes) :=
  ∀ i < values.length, wordAt mem (base + BitVec.ofNat 64 (8*i)) = values[i]!

variable {base : Address} {values : List Address} {mem m : Bytes} {prof : Profile} {p : Buffers}

theorem Spill.keep (s : Spill base values mem)
    (h : ∀ i < values.length, wordAt m (base + BitVec.ofNat 64 (8*i)) =
      wordAt mem (base + BitVec.ofNat 64 (8*i))) : Spill base values m :=
  fun i hi => (h i hi).trans (s i hi)

theorem Geometry.stateWord (g : Geometry prof p) {d : Nat}
    (fit : d + 8 ≤ p.extent) : (ptr p d).toNat + 8 ≤ 2^64 :=
  (subvalid g.stateValid (g.state fit (by decide)))

theorem Geometry.stateAligned (g : Geometry prof p) {d : Nat}
    (fit : d + 8 ≤ p.extent) (align : d % 8 = 0) : (ptr p d).toNat % 8 = 0 := by
  rw [g.address fit (by decide)]
  have := g.aligned.1
  omega

theorem Geometry.baseNat (g : Geometry prof p) :
    (p.stackBase prof).toNat = p.sp.toNat - stackWritable prof := by
  have bound := g.stackNonWrapping
  have := p.sp.isLt
  simp only [Buffers.stackBase, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show stackWritable prof < 2^64 by omega)]
  omega

theorem Geometry.frameAddress (g : Geometry prof p) {d : Nat}
    (fit : d + 8 ≤ stackWritable prof + prof.stack) :
    (p.stackBase prof + BitVec.ofNat 64 d).toNat = p.sp.toNat - stackWritable prof + d := by
  rw [← g.baseNat]
  exact offset_nat g.stackValid fit (by decide)

theorem Layout_align (l : Layout) : l.stream % 8 = 0 ∧ l.conn % 8 = 0 ∧ ∀ i, l.slot i % 8 = 0 := by
  unfold Layout.stream Layout.conn Layout.slot Layout.table ConnAt.slotOffset ConnAt.tableOffset
    ConnAt.stride StreamAt.slotOffset StreamAt.tableOffset StreamAt.stride
  refine ⟨?_, ?_, fun i => ?_⟩ <;> omega

end Quic.StreamFree.Registered
