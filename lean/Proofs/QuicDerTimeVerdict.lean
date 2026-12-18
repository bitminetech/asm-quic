import Proofs.QuicDerTimeDays

namespace Quic.DerTime.Registered
open Quic.Baseline EthLib.Networking.Libp2p.Tls

def wrongDate (x : Input) (n : Nat) : Bool :=
  decide (11 < (value x n 1 - 1#64).toNat) || decide (value x n 2 = 0#64) ||
    decide ((dayWord x n).toNat < (value x n 2).toNat)

def wrongTime (x : Input) (n : Nat) : Bool :=
  decide (23 < (value x n 3).toNat) || decide (59 < (value x n 4).toNat) ||
    decide (59 < (value x n 5).toNat)

def timestamp (x : Input) (n : Nat) :=
  timeWord (yearWord x n).toNat (value x n 1).toNat (value x n 2).toNat
    (value x n 3).toNat (value x n 4).toNat (value x n 5).toNat

variable {x : Input} {n : Nat}

theorem dateOK : ¬ wrongDate x n ↔
    1 ≤ (value x n 1).toNat ∧ (value x n 1).toNat ≤ 12 ∧
    1 ≤ (value x n 2).toNat ∧ (value x n 2).toNat ≤ (dayWord x n).toNat := by
  simp only [wrongDate,Bool.or_eq_true,decide_eq_true_eq]
  bv_omega

theorem clockOK : ¬ wrongTime x n ↔
    (value x n 3).toNat < 24 ∧ (value x n 4).toNat < 60 ∧ (value x n 5).toNat < 60 := by
  simp only [wrongTime,Bool.or_eq_true,decide_eq_true_eq]
  omega

def invalid (x : Input) (n : Nat) := bad x n || wrongDate x n || wrongTime x n

theorem verdict (sh : Shape x n) :
    reference x = if invalid x n then reject else Result.mk 1 (timestamp x n) := by
  by_cases err : bad x n
  · simp [invalid,err,yearRejected sh err]
  have nz := (yearGood sh err).1
  have ok : value x n 0 ≠ -1 := by
    intro e
    exact err (by simp only [bad,e,decide_true,Bool.true_or])
  have good := @dateOK x n
  rw [dayWord_nat,yearNat sh ok] at good
  rw [assembled_eq sh,assembled,if_neg ok,fields]
  unfold timestamp
  rw [yearNat sh ok]
  have same : normalYear n (value x n 0).toNat = yearNumber x n := rfl
  rw [same]
  simp only [invalid,Bool.or_eq_true,err,Bool.false_eq_true,false_or]
  split
  next valid =>
    obtain ⟨_,m,m',d,d',t⟩ := valid
    exact (if_neg (not_or.mpr ⟨good.mpr ⟨m,m',d,d'⟩,clockOK.mpr t⟩)).symm
  next failure =>
    rw [if_pos]
    by_cases date : wrongDate x n
    · exact .inl date
    by_cases time : wrongTime x n
    · exact .inr time
    obtain ⟨m,m',d,d'⟩ := good.mp date
    exact (failure ⟨nz,m,m',d,d',clockOK.mp time⟩).elim

end Quic.DerTime.Registered
