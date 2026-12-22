import Expected.QuicHeapAllocContract

namespace Quic.HeapAlloc.Registered

open Quic.Baseline

theorem offset_nat {r : Region} (v : r.Valid) {d w : Nat}
    (fit : d + w ≤ r.size) (pos : 0 < w) :
    (r.base + BitVec.ofNat 64 d).toNat = r.base.toNat + d := by
  unfold Region.Valid at v
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show d < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + d < 2^64 by omega)]

theorem inside_offset {r : Region} (v : r.Valid) {d w : Nat}
    (fit : d + w ≤ r.size) (pos : 0 < w) :
    inside r (r.base + BitVec.ofNat 64 d) w := by
  unfold inside
  rw [offset_nat v fit pos]
  omega

theorem offset_in {r : Region} (v : r.Valid) {a : Address} {w d : Nat}
    (fit : inside r a w) (hi : d < w) :
    r.Contains (a + BitVec.ofNat 64 d) := by
  unfold Region.Valid at v
  unfold inside at fit
  unfold Region.Contains
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show d < 2^64 by omega),
    Nat.mod_eq_of_lt (show a.toNat + d < 2^64 by omega)]
  omega

end Quic.HeapAlloc.Registered
