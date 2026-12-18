import Expected.QuicOnMaxStreamDataExecution
import Proofs.QuicHeapAllocRegion

namespace Quic.OnMaxStreamData.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

theorem site_offset {d : Nat} {base : Address} (small : d < 2^64) :
    (base + BitVec.ofNat 64 d - base).toNat = d := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

theorem Geometry.site {prof : Profile} {p : Buffers} (g : Geometry prof p)
    {d : Nat} (below : d < (p.code prof).size) :
    (p.code prof).Contains ((p.code prof).base + BitVec.ofNat 64 d) := by
  have valid := g.valid (p.code prof) (by simp only [Buffers.images, List.cons_append, List.mem_cons]; exact .inr (.inr (.inr (.inr (.inl trivial)))))
  have eq := HeapAlloc.Registered.offset_nat valid (d := d) (w := 1) below (by decide)
  unfold Region.Contains
  rw [eq]
  omega

end Quic.OnMaxStreamData.Registered
