import Expected.QuicRxLimitsBaseline

namespace Quic.RxLimits

open Baseline

theorem inside_offset (r : Region) (valid : r.Valid) {off : Nat} (inside : off < r.size) :
    r.Contains (address r.base off) := by
  unfold Region.Valid at valid
  have offBound : off < 2^64 := by omega
  have sumBound : r.base.toNat + off < 2^64 := by omega
  simp only [Region.Contains, address, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt offBound, Nat.mod_eq_of_lt sumBound]
  omega

theorem fits_offset (r : Region) (valid : r.Valid) {off w : Nat}
    (size : off + w ≤ r.size) (pos : 0 < w) :
    Fits r (address r.base off) w := by
  unfold Region.Valid at valid
  have offBound : off < 2^64 := by omega
  have sumBound : r.base.toNat + off < 2^64 := by omega
  simp only [Fits, address, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt offBound, Nat.mod_eq_of_lt sumBound]
  omega

theorem fits_contains (r : Region) (valid : r.Valid) {p : Address} {w i : Nat}
    (fits : Fits r p w) (hi : i < w) : r.Contains (address p i) := by
  unfold Region.Valid at valid
  unfold Fits at fits
  have offBound : i < 2^64 := by omega
  have sumBound : p.toNat + i < 2^64 := by omega
  simp only [Region.Contains, address, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt offBound, Nat.mod_eq_of_lt sumBound]
  omega

theorem outside_byte (r : Region) (valid : r.Valid) {p a : Address} {width : Nat}
    (fits : Fits r p width) (outside : ¬ r.Contains a) :
    ∀ i < width, a ≠ address p i :=
  fun _ hi eq => outside (eq ▸ fits_contains r valid fits hi)

theorem disjoint_symm {r q : Region} (h : r.Disjoint q) : q.Disjoint r :=
  fun a inQ inR => h a inR inQ

theorem separated {r q : Region} {regions : List Region}
    (sep : List.Pairwise Region.Disjoint regions) (hr : r ∈ regions) (hq : q ∈ regions)
    (hne : r ≠ q) : r.Disjoint q := by
  induction regions with
  | nil => simp at hr
  | cons head tail ih =>
    obtain ⟨headSep, tailSep⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp hr with rfl | inTailR
    · rcases List.mem_cons.mp hq with e | hq
      · exact (hne e.symm).elim
      · exact headSep q hq
    · rcases List.mem_cons.mp hq with rfl | inTailQ
      · exact disjoint_symm (headSep r inTailR)
      · exact ih tailSep inTailR inTailQ

end Quic.RxLimits
