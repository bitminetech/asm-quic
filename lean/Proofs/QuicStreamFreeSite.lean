import Proofs.QuicStreamFreeDeterminism
import Proofs.QuicHeapAllocRegion

namespace Quic.StreamFree.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

theorem site_offset {d : Nat} {base : Address} (small : d < 2^64) :
    (base + BitVec.ofNat 64 d - base).toNat = d := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

theorem Geometry.site {prof : Profile} {p : Buffers} (g : Geometry prof p)
    (k : Part) {d : Nat} (below : d < (k.region prof p).size) :
    (k.region prof p).Contains ((k.region prof p).base + BitVec.ofNat 64 d) := by
  have valid := g.codeValid _ (k.member prof p)
  have eq := HeapAlloc.Registered.offset_nat valid (d := d) (w := 1) below (by decide)
  unfold Region.Contains
  rw [eq]
  omega

end Quic.StreamFree.Registered
