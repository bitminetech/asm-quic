import Reference.QuicLayout

namespace Quic.Layout

/-- The table and alignment computation in one machine word. -/
def streamWord (connections : BitVec 64) : BitVec 64 := 1480 + connections * 2520

def heapWord (connections streams : BitVec 64) : BitVec 64 :=
  (streamWord connections + streams * 352 + 63) &&& 0xffffffffffffffc0#64

def totalWord (connections streams capacity : BitVec 64) : BitVec 64 :=
  heapWord connections streams + capacity

private theorem align_mask (x : BitVec 64) :
    x &&& 0xffffffffffffffc0#64 = (x >>> 6) <<< 6 := by
  have finite : ∀ i : Fin 64, (0xffffffffffffffc0#64).getLsbD i.val = decide (6 ≤ i.val) := by
    decide +kernel
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  have mask := finite ⟨i, h⟩
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  rw [mask]
  by_cases low : i < 6
  · simp [low, show ¬6 ≤ i by omega]
  · have high : 6 ≤ i := by omega
    simp [h, high]

private theorem align_toNat (x : BitVec 64) :
    (x &&& 0xffffffffffffffc0#64).toNat = x.toNat / 64 * 64 := by
  rw [align_mask, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have bound := x.isLt
  have below : x.toNat / 64 * 64 < 2^64 := by omega
  exact Nat.mod_eq_of_lt below

theorem streamWord_exact (x : BitVec 64) (hx : x.toNat < 2^16) :
    (streamWord x).toNat = 1480 + x.toNat * 2520 := by
  have mul : x.toNat * 2520 < 2^64 := by omega
  have sum : 1480 + x.toNat * 2520 < 2^64 := by omega
  simp [streamWord, BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_eq_of_lt mul,
    Nat.mod_eq_of_lt sum]

theorem heapWord_exact (x y : BitVec 64) (hx : x.toNat < 2^16) (hy : y.toNat ≤ 2^20) :
    (heapWord x y).toNat = (1480 + x.toNat * 2520 + y.toNat * 352 + 63) / 64 * 64 := by
  have mul : y.toNat * 352 < 2^64 := by omega
  have sum : 1480 + x.toNat * 2520 + y.toNat * 352 < 2^64 := by omega
  have round : 1480 + x.toNat * 2520 + y.toNat * 352 + 63 < 2^64 := by omega
  unfold heapWord
  rw [align_toNat]
  simp [BitVec.toNat_add, BitVec.toNat_mul, streamWord_exact x hx,
    Nat.mod_eq_of_lt mul, Nat.mod_eq_of_lt sum, Nat.mod_eq_of_lt round]

theorem totalWord_exact (x y z : BitVec 64) (hx : x.toNat < 2^16)
    (hy : y.toNat ≤ 2^20) (hz : z.toNat ≤ 2^40) :
    (totalWord x y z).toNat =
      (1480 + x.toNat * 2520 + y.toNat * 352 + 63) / 64 * 64 + z.toNat := by
  have sum : (1480 + x.toNat * 2520 + y.toNat * 352 + 63) / 64 * 64 + z.toNat < 2^64 := by
    omega
  simp [totalWord, BitVec.toNat_add, heapWord_exact x y hx hy, Nat.mod_eq_of_lt sum]

theorem powerTest_exact (x : BitVec 64) (hx : 0 < x.toNat) :
    (x &&& (x - 1)) = 0 ↔ x.toNat &&& (x.toNat - 1) = 0 := by
  have sub : (x - 1).toNat = x.toNat - 1 := by
    simp only [BitVec.toNat_sub]
    change (2^64 - 1 + x.toNat) % 2^64 = x.toNat - 1
    have big := x.isLt
    have same : 2^64 - 1 + x.toNat = x.toNat - 1 + 2^64 := by omega
    rw [same, Nat.add_mod_right, Nat.mod_eq_of_lt (show x.toNat - 1 < 2^64 by omega)]
  rw [← BitVec.toNat_inj, BitVec.toNat_and, sub]
  rfl

theorem calculation_exact (c : Config) (h : valid c)
    (x y z : BitVec 64) (hc : x.toNat = c.connections) (hs : y.toNat = c.streams)
    (hh : z.toNat = c.heapBytes) :
    (streamWord x).toNat = (calculate c).streamOffset ∧
    (heapWord x y).toNat = (calculate c).heapOffset ∧
    (totalWord x y z).toNat = (calculate c).stateSize := by
  have cx : x.toNat < 2^16 := hc ▸ h.2.2.2.1.2
  have cy : y.toNat ≤ 2^20 := hs ▸ h.2.2.2.2.1.2
  have cz : z.toNat ≤ 2^40 := hh ▸ h.2.2.2.2.2.1.2.1
  simp [streamWord_exact x cx, heapWord_exact x y cx cy, totalWord_exact x y z cx cy cz,
    hc, hs, hh, calculate]

end Quic.Layout
