import Reference.QuicOnLossTimer
import Reference.QuicPTOPeriodUncapped

namespace Quic.OnLossTimer
open Quic.SetLossTimer (Space Recovery Word unset latest deadline)
open Quic.SetLossTimer.RFC9002 (duration flightDeadline probeDeadline)

set_option maxHeartbeats 1000000

def consider (t : Space → Word) (best : Option Space) (s : Space) :=
  if (t s).toNat < ((best.map t).getD unset).toNat then some s else best

def scan (t : Space → Word) :=
  consider t (consider t (consider t none .initial) .handshake) .application

theorem before_none (x : Word) : x.toNat < unset.toNat ↔ x ≠ unset := by
  rw [Ne,← BitVec.toNat_inj]
  have ub := x.isLt
  change x.toNat < 18446744073709551615 ↔ x.toNat ≠ 18446744073709551615
  omega

theorem scanned (t : Space → Word) : scan t = earliest t := by
  have i := before_none (t .initial)
  have h := before_none (t .handshake)
  have a := before_none (t .application)
  have hi : (t .initial).toNat ≤ unset.toNat := by
    by_cases eq : t .initial = unset
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_of_lt (i.mpr eq)
  have hh : (t .handshake).toNat ≤ unset.toNat := by
    by_cases eq : t .handshake = unset
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_of_lt (h.mpr eq)
  have ha : (t .application).toNat ≤ unset.toNat := by
    by_cases eq : t .application = unset
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_of_lt (a.mpr eq)
  by_cases qi : (t .initial).toNat < unset.toNat
  · by_cases qh : (t .handshake).toNat < (t .initial).toNat <;>
      simp only [scan,consider,earliest,Option.map_none,Option.getD_none,Option.map_some,
        Option.getD_some,qi,qh,if_true,if_false,← BitVec.toNat_inj]
    all_goals repeat' first | rfl | split | omega
  · by_cases qh : (t .handshake).toNat < unset.toNat <;>
      simp only [scan,consider,earliest,Option.map_none,Option.getD_none,Option.map_some,
        Option.getD_some,qi,qh,if_true,if_false,← BitVec.toNat_inj]
    all_goals repeat' first | rfl | split | omega

theorem absent (t : Space → Word) :
    earliest t = none ↔ ∀ s, t s = unset := by
  simp only [earliest]
  constructor
  · intro result
    split at result
    · rename_i eq
      intro s
      cases s
      · exact eq.1
      · exact eq.2.1
      · exact eq.2.2
    · split at result
      · contradiction
      split at result <;> contradiction
  · intro h
    rw [if_pos ⟨h _,h _,h _⟩]

theorem selected (t : Space → Word) (s : Space) (ok : earliest t = some s) :
    t s ≠ unset ∧ ∀ k, (t s).toNat ≤ (t k).toNat := by
  have least : ∀ k, (t s).toNat ≤ (t k).toNat := by
    simp only [earliest] at ok
    intro k
    split at ok
    · contradiction
    split at ok
    · cases ok; cases k <;> omega
    split at ok <;> cases ok <;> cases k <;> omega
  refine ⟨?_,least⟩
  intro eq
  have no : earliest t = none := by
    apply (absent _).mpr
    intro k
    apply Classical.byContradiction
    intro bad
    have lt := (before_none _).mpr bad
    have le := least k
    rw [eq] at le
    omega
  rw [no] at ok
  contradiction

theorem increment_eq (c : Word) : increment c = if c = unset then c else c+1 := by
  apply BitVec.toNat_inj.mp
  split
  · rename_i hc
    subst c
    decide
  · rename_i hc
    have lt := (before_none c).mpr hc
    change c.toNat < 18446744073709551615 at lt
    simp only [increment,BitVec.toNat_ofNat,BitVec.toNat_add,show (1 : Word).toNat = 1 by rfl]
    rw [Nat.min_eq_left (by omega)]

def narrowedPeriod (r : Recovery) (s : Space) : Word :=
  (PTOPeriodUncapped.period s.id r.smooth r.variance r.delay r.backoff).2.getD unset

theorem period_duration (r : Recovery) (s : Space) :
    PTOPeriodUncapped.duration s.id r.smooth r.variance r.delay r.backoff = duration r s := by
  cases s <;> rfl

theorem period_eq (r : Recovery) (s : Space) :
    narrowedPeriod r s = BitVec.ofNat 64 (min (duration r s) (2^64-1)) := by
  have small : s.id.toNat ≤ 2 := by cases s <;> decide
  simp only [narrowedPeriod,PTOPeriodUncapped.period,period_duration,small,true_and]
  split
  · rename_i h
    rw [Nat.min_eq_left (by omega)]
    rfl
  · rename_i h
    rw [Nat.min_eq_right (by omega)]
    rfl

theorem period_deadline (r : Recovery) (s : Space) (base : Word) :
    deadline base (narrowedPeriod r s).toNat = probeDeadline r s base := by
  rw [period_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold probeDeadline deadline
  have top : latest.toNat = 2^64-2 := rfl
  rw [top]
  congr 1
  omega

end Quic.OnLossTimer
