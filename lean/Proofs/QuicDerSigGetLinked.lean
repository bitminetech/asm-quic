import Expected.QuicDerSigGetBaseline
import Proofs.QuicDerIntGetBaseline

namespace Quic.DerSigGet

open Quic.Baseline (Address)
open Quic.DerIntGet (address add_toNat region)
open Quic.Put24.Contract (Profile Load)

def integerDistance : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 224
  | _ => 256

theorem linkedIntegerDistance (p : Profile) :
    (integerEntry p).toNat + integerDistance p = (linkedEntry p).toNat := by
  cases p <;> decide

theorem actualIntegerDistance {p : Profile} {outer : Load p} (linked : Incoming outer) :
    integerActual outer = outer.actualEntry - BitVec.ofNat 64 (integerDistance p) := by
  rw [integerActual, outer.entryIdentity, linked.1]
  have h : integerEntry p = linkedEntry p - BitVec.ofNat 64 (integerDistance p) := by
    cases p <;> decide
  rw [h]
  bv_omega

theorem pageOffset {p : Profile} {outer : Load p} (linked : Incoming outer) :
    outer.actualEntry.toNat % 4096 = (linkedEntry p).toNat % 4096 := by
  have page : outer.slide.toNat % 4096 = 0 := by
    by_cases mac : p = .macosArm
    · rw [← Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 16384)]
      have big : outer.slide.toNat % 16384 = 0 := by simpa [mac] using outer.pageSlide
      rw [big, Nat.zero_mod]
    · simpa [mac] using outer.pageSlide
  rw [outer.entryIdentity, linked.1, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (by decide : 4096 ∣ 2 ^ 64), Nat.add_mod, page,
    Nat.add_zero, Nat.mod_mod]

theorem calleeBeforeWrapper {p : Profile} {outer : Load p} (linked : Incoming outer) :
    integerDistance p ≤ outer.actualEntry.toNat := by
  have low : integerDistance p ≤ (linkedEntry p).toNat % 4096 := by
    cases p <;> decide
  rw [← pageOffset linked] at low
  exact Nat.le_trans low (Nat.mod_le _ _)

theorem nestedLoad {p : Profile} {outer : Load p} (linked : Incoming outer) {site bound : Nat}
    (siteRegistered : site ∈ integerSites p) (within : site < bound) (valid : (region outer.actualEntry bound).Valid) :
    ∃ inner : Load p, Nested outer inner site := by
  have offSmall : site < 2 ^ 64 := by
    change outer.actualEntry.toNat + bound ≤ 2 ^ 64 at valid
    omega
  have integerNat : (integerActual outer).toNat = outer.actualEntry.toNat - integerDistance p := by
    have low := calleeBeforeWrapper linked
    rw [actualIntegerDistance linked]
    have hd : (BitVec.ofNat 64 (integerDistance p)).toNat = integerDistance p := by
      cases p <;> decide
    have ordered : BitVec.ofNat 64 (integerDistance p) ≤ outer.actualEntry := by
      change (BitVec.ofNat 64 (integerDistance p)).toNat ≤ outer.actualEntry.toNat
      rw [hd]
      exact low
    rw [BitVec.toNat_sub_of_le ordered, hd]
  have actualSum : (address outer.actualEntry site).toNat = outer.actualEntry.toNat + site :=
    add_toNat outer.actualEntry valid within
  have linkedSum : (address (linkedEntry p) site).toNat = (linkedEntry p).toNat + site := by
    have limit : (linkedEntry p).toNat + site < 2 ^ 64 := by
      cases p <;> simp [integerSites] at siteRegistered <;> rcases siteRegistered with rfl | rfl <;> decide
    simp [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offSmall,
      Nat.mod_eq_of_lt limit]
  let inner : Load p := {
    linkedEntry := integerEntry p
    linkedCall := address (linkedEntry p) site
    slide := outer.slide
    actualEntry := integerActual outer
    actualCall := address outer.actualEntry site
    entryIdentity := rfl
    callIdentity := by rw [outer.entryIdentity, linked.1]; unfold address; bv_omega
    pageSlide := outer.pageSlide
    elfFixed := outer.elfFixed
    entryNoWrap := by
      have linear := outer.entryNoWrap
      rw [linked.1] at linear
      have shift := linkedIntegerDistance p
      have low := calleeBeforeWrapper linked
      rw [integerNat]
      omega
    callNoWrap := by
      have linear := outer.entryNoWrap
      rw [linked.1] at linear
      rw [actualSum, linkedSum]
      omega
    displacement := integerEntry p - address (linkedEntry p) site
    linkedTarget := by bv_omega
  }
  exact ⟨inner, rfl, rfl, by change address (linkedEntry p) site = _; rw [linked.1], rfl, rfl⟩

end Quic.DerSigGet
