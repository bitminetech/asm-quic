import Proofs.QuicDerTimeVerdict

namespace Quic.DerTime.Registered
open Quic.Baseline

def clockWord (x : Input) (n : Nat) :=
  value x n 3 * 3600 + value x n 4 * 60 + value x n 5

def shiftedYear (x : Input) (n : Nat) :=
  if 2 < (value x n 1).toNat then yearWord x n else yearWord x n - 1

def dayOfYear (month day : Address) :=
  ((month+9) % 12 * 153 + 2) / 5 + day - 1

def yearDays (yr : Address) :=
  yr * 365 + (yr >>> 2) - yr / 100

def fromMarch (y month day : Address) :=
  y / 400 * 146097 + (yearDays (y % 400) + dayOfYear month day)

def unixWord (x : Input) (n : Nat) :=
  (fromMarch (shiftedYear x n) (value x n 1) (value x n 2) - 719468) * 86400 +
    clockWord x n

theorem quarter (v : Address) : (v >>> 2) = v / 4 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_udiv]
  rfl

theorem yearsElapsed (v : Address) (small : v.toNat < 400) :
    yearDays v = BitVec.ofNat 64 (365 * v.toNat + v.toNat / 4 - v.toNat / 100) := by
  have fit : v.toNat / 100 < 2^64 := by omega
  have ge : v.toNat / 100 ≤ 365 * v.toNat + v.toNat / 4 := by omega
  rw [yearDays,quarter,←BitVec.ofNat_sub_ofNat_of_le _ _ fit ge,BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [show v.toNat / 4 = (v / 4).toNat by rw [BitVec.toNat_udiv];rfl,
      show v.toNat / 100 = (v / 100).toNat by rw [BitVec.toNat_udiv];rfl]
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [BitVec.mul_comm]
  rfl

theorem daysElapsed (m d : Address) (hi : m.toNat ≤ 12) (first : 0 < d.toNat) :
    dayOfYear m d = BitVec.ofNat 64 ((153 * ((m.toNat + 9) % 12) + 2) / 5 + d.toNat - 1) := by
  have mp : ((m + 9) % 12).toNat = (m.toNat+9) % 12 := by
    rw [BitVec.toNat_umod,BitVec.toNat_add,show (9 : Address).toNat = 9 by rfl,
      Nat.mod_eq_of_lt (show m.toNat+9 < 2^64 by omega)]
    rfl
  have num : (((m+9) % 12 * 153 + 2) / 5).toNat = (153 * ((m.toNat+9) % 12) + 2) / 5 := by
    rw [BitVec.toNat_udiv,BitVec.toNat_add,BitVec.toNat_mul,mp]
    change (((m.toNat+9) % 12 * 153) % 2^64 + 2) % 2^64 / 5 = _
    omega
  rw [dayOfYear,←num,←BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega),BitVec.ofNat_add]
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rfl

theorem marchWord (y m d : Address) (pos : 0 < y.toNat) (hi : m.toNat ≤ 12)
    (first : 0 < d.toNat) :
    fromMarch (if 2 < m.toNat then y else y-1) m d =
      BitVec.ofNat 64 (march y.toNat m.toNat d.toNat) := by
  let z := if 2 < m.toNat then y else y-1
  have eq : (if m.toNat ≤ 2 then y.toNat-1 else y.toNat) = z.toNat := by
    unfold z
    split <;> split <;> bv_omega
  have splitYear : z.toNat - z.toNat / 400 * 400 = (z % 400).toNat := by
    rw [BitVec.toNat_umod,Nat.mod_eq_sub_div_mul]
    rfl
  have small : (z % 400).toNat < 400 := by
    rw [BitVec.toNat_umod]
    exact Nat.mod_lt _ (show 0 < 400 by decide)
  change fromMarch z m d = _
  unfold fromMarch march
  dsimp only
  rw [eq,splitYear,yearsElapsed _ small,daysElapsed _ _ hi first]
  rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul,
    show z.toNat / 400 = (z / 400).toNat by rw [BitVec.toNat_udiv];rfl,
    BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rfl

theorem stampWord {x : Input} {n : Nat} (sh : Shape x n) (ok : ¬ invalid x n) :
    unixWord x n = timestamp x n := by
  simp only [invalid,Bool.or_eq_true,not_or] at ok
  have dates := dateOK.mp ok.1.2
  have good := yearGood sh ok.1.1
  have known := ok.1.1
  simp only [bad,Bool.or_eq_true,not_or,decide_eq_true_eq] at known
  have pos : 0 < (yearWord x n).toNat := by rw [yearNat sh known.1];exact good.1
  rw [unixWord,shiftedYear,marchWord _ _ _ pos dates.2.1 dates.2.2.1,timestamp,timeWord,clockWord]
  simp only [BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rfl

end Quic.DerTime.Registered
