import Proofs.QuicDerTimePieces

namespace Quic.DerTime.Registered

open Quic.Baseline EthLib.Networking.Libp2p.Tls

def yearNumber (x : Input) (n : Nat) := normalYear n (value x n 0).toNat
def yearWord (x : Input) (n : Nat) := BitVec.ofNat 64 (yearNumber x n)

def bad (x : Input) (n : Nat) := decide (value x n 0 = -1) || decide (yearWord x n = 0)

variable {x : Input} {n : Nat}

theorem yearSmall (sh : Shape x n) (valid : value x n 0 ≠ -1) :
    yearNumber x n < 10000 := by
  have bound : (value x n 0).toNat < 10 ^ n := by
    unfold value at *
    cases h : decimal (piece x n 0) with
    | error err => exact (valid (digits_bad h)).elim
    | ok v =>
      obtain ⟨eq,lt⟩ := digits_ok h (sh.fits (by decide))
      rw [eq]
      rw [sh.length (by decide)] at lt
      exact lt
  unfold yearNumber normalYear
  rcases sh.format with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [Nat.reducePow] at bound <;>
    simp <;> first | assumption | (split <;> omega)

theorem yearNat (sh : Shape x n) (valid : value x n 0 ≠ -1) :
    (yearWord x n).toNat = yearNumber x n := by
  have := yearSmall sh valid
  rw [yearWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem yearGood (sh : Shape x n) (valid : ¬ bad x n) :
    0 < yearNumber x n ∧ yearNumber x n < 10000 := by
  simp [bad] at valid
  have h := valid.2
  rw [← BitVec.toNat_inj,yearNat sh valid.1] at h
  exact ⟨Nat.pos_of_ne_zero h,yearSmall sh valid.1⟩

theorem yearRejected (sh : Shape x n) (h : bad x n) : reference x = reject := by
  rw [assembled_eq sh,assembled]
  split
  · rfl
  next ok =>
    simp only [bad,Bool.or_eq_true,decide_eq_true_eq,ok,false_or] at h
    have zero := (yearNat sh ok).symm.trans (congrArg BitVec.toNat h)
    change normalYear n (value x n 0).toNat = 0 at zero
    simp [fields,zero]

theorem shortWord (x : Input) :
    (BitVec.ofNat 64 x.tag.toNat ≠ 23#64) ↔ x.tag ≠ 23 := by
  rw [ne_eq,ne_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := x.tag.toNat_lt;omega),←UInt8.toNat_inj]
  rfl

theorem yearLong (sh : Shape x n) (h : x.tag ≠ 23) :
    value x n 0 = yearWord x n := by
  rcases sh.format with ⟨a,_⟩ | ⟨_,rfl⟩
  · contradiction
  · simp [yearWord,yearNumber,normalYear]

theorem yearShort (sh : Shape x n) (h : x.tag = 23) :
    (if 50 ≤ (value x n 0).toNat then value x n 0 else value x n 0 + 100) + 1900 =
      yearWord x n := by
  have two : n = 2 := by
    rcases sh.format with ⟨_,hh⟩ | ⟨hh,_⟩
    · exact hh
    · rw [h] at hh;contradiction
  unfold yearWord yearNumber normalYear
  rw [if_pos two]
  by_cases ge : 50 ≤ (value x n 0).toNat
  · rw [if_pos ge,if_neg (Nat.not_lt.mpr ge),BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    bv_omega
  · rw [if_neg ge,if_pos (Nat.lt_of_not_ge ge),BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    bv_omega

end Quic.DerTime.Registered
