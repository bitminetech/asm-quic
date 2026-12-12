import Proofs.QuicHeapAllocReference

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

theorem leases_no_code {p : Buffers} {text stackBytes : Nat}
    (l : Leases p text stackBytes) {addr : Address} {width : Nat}
    (writable : inside p.stateRegion addr width ∨ inside p.payloadRegion addr width) :
    ∀ i < width, ∀ j < text,
      addr + BitVec.ofNat 64 i ≠ p.entry + BitVec.ofNat 64 j := by
  intro i wi j jt eq
  have code : (Region.mk p.entry text).Valid := l.valid _ (by simp)
  have inCode : (Region.mk p.entry text).Contains (p.entry + BitVec.ofNat 64 j) := by
    apply offset_in code (a := p.entry) (w := text)
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact jt
  rw [← eq] at inCode
  rcases writable with hs | hp
  · exact l.stateApart _ (by simp) _ (offset_in (l.valid _ (by simp)) hs wi) inCode
  · exact l.payloadApart _ (by simp) _ (offset_in (l.valid _ (by simp)) hp wi) inCode

theorem stateFits {p : Buffers} {text stackBytes : Nat}
    (leases : Leases p text stackBytes) {off width : Nat}
    (fit : off + width ≤ p.extent) (positive : 0 < width) :
    inside p.stateRegion (p.state + BitVec.ofNat 64 off) width :=
  inside_offset (leases.valid _ (by simp)) fit positive

theorem fits_top {p : Buffers} {text stackBytes : Nat}
    (leases : Leases p text stackBytes) {a : Address} {w : Nat}
    (loc : inside p.stateRegion a w ∨ inside p.requestRegion a w ∨ inside p.payloadRegion a w) :
    a.toNat + w ≤ 2^64 := by
  rcases loc with hs | hr | hp
  · exact Nat.le_trans hs.2 (leases.valid p.stateRegion (by simp))
  · exact Nat.le_trans hr.2 (leases.valid p.requestRegion (by simp))
  · exact Nat.le_trans hp.2 (leases.valid p.payloadRegion (by simp))

end Quic.HeapAlloc.Registered
