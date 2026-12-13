import Expected.QuicStreamReadContract

namespace Quic.StreamRead

open Quic.Baseline
open Quic.Put24.Contract (Profile)

@[simp] theorem address_zero (a : Address) : address a 0 = a := by simp [address]

theorem address_add (a : Address) (i j : Nat) :
    address (address a i) j = address a (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem address_toNat (base : Address) (off : Nat) (less : base.toNat + off < 2^64) :
    (address base off).toNat = base.toNat + off := by
  unfold address
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt less]

theorem address_within (r : Region) (valid : r.Valid) (off width : Nat)
    (positive : 0 < width) (bounded : off + width ≤ r.size) :
    Within r (address r.base off) width := by
  unfold Region.Valid at valid
  unfold Within
  rw [address_toNat r.base off (by omega)]
  constructor <;> omega

theorem Within.contains {r : Region} {a : Address} {width : Nat} (h : Within r a width)
    (w : 0 < width) : r.Contains a :=
  ⟨h.1, by have := h.2; omega⟩

theorem Within.byte {r : Region} (valid : r.Valid) {a : Address} {w : Nat}
    (h : Within r a w) {i : Nat} (index : i < w) : r.Contains (address a i) := by
  unfold Region.Valid at valid
  obtain ⟨lower, upper⟩ := h
  unfold Region.Contains
  rw [address_toNat a i (by omega)]
  omega

theorem within_separate {p : Profile} {k : Public} (geometry : Geometry p k)
    {r : Region} (loan : r ∈ dataLoans p k) {a : Address} {w : Nat}
    (read : Within r a w) {i : Nat} (index : i < w) :
    ¬ (destinationRegion k).Contains (address a i) := by
  have h := geometry.separate r (List.mem_cons_of_mem _ loan)
  have valid := geometry.validReads r (List.mem_cons_of_mem _ loan)
  intro overlap
  exact h _ overlap (read.byte valid index)

theorem destination_address {p : Profile} {k : Public} (geometry : Geometry p k)
    (fits : destinationFits k.values) {i : Nat} (index : i < k.values.count) :
    (destinationRegion k).Contains (address (destination k).base i) := by
  unfold destination destinationFits at *
  rw [if_pos fits, address_add]
  apply Within.contains _ (show 0 < 1 by decide)
  exact address_within _ geometry.validDestination _ _ (by decide) (by
    change k.values.destinationStart + i + 1 ≤ k.values.destinationExtent
    omega)

theorem fits_output_address {p : Profile} {k : Public} (geometry : Geometry p k)
    (fits : destinationFits k.values) {i : Nat} (index : i < k.values.count) :
    Within (destination k) (address (destination k).base i) 1 := by
  have chosen : destination k = ⟨address k.dst k.values.destinationStart,k.values.count⟩ :=
    if_pos fits
  apply address_within
  · rw [chosen]
    have valid := geometry.validDestination
    unfold Region.Valid at valid ⊢
    change k.dst.toNat + k.values.destinationExtent ≤ 2 ^ 64 at valid
    change (address k.dst k.values.destinationStart).toNat + k.values.count ≤ 2 ^ 64
    have positive : 0 < k.values.count := by omega
    have room := fits
    unfold destinationFits at room
    rw [address_toNat _ _ (by omega)]
    omega
  · decide
  · rw [chosen]
    change i + 1 ≤ k.values.count
    omega

end Quic.StreamRead
