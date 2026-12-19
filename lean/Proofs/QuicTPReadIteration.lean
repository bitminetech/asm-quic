import Proofs.QuicTPReadOption

namespace Quic.TPRead.Registered

/-- Each step stops at the error label or strictly advances the input. -/
inductive Stops (handles : Pending → Nat → Prop) (c : Context) : Pending → Wire → Prop where
  | malformed {q wire} (bad : field wire = none) (missing : wire = [] → 15 ∉ q.seen) :
      Stops handles c q wire
  | rejected {q wire key v xs} (ok : field wire = some (key,v,xs)) (kind : handles q key)
      (failure : accept c q key v = none) : Stops handles c q wire
  | next {q wire key v xs next} (ok : field wire = some (key,v,xs)) (kind : handles q key)
      (passed : accept c q key v = some next) (tail : Stops handles c next xs) :
      Stops handles c q wire

def simple (q : Pending) (key : Nat) : Prop :=
  16 < key ∨ (key ≤ 16 ∧ key ∈ q.seen) ∨ key = 12 ∨ key = 13

variable {handles : Pending → Nat → Prop} {c d : Context}
  {q q' : Pending} {wire y : Wire}

theorem Stops.failure (stop : Stops handles c q wire) :
    parse c (wire.length/2) q wire = none := by
  induction stop with
  | @malformed p x bad missing =>
    by_cases empty : x = []
    · have absent := missing empty
      subst x
      simp [parse,complete,absent]
    · exact badField empty bad _ _ _
  | rejected ok _ reject => exact rejectedField ok reject
  | next ok _ pass _ ih => exact (acceptedField ok pass).trans ih

theorem Stops.other (stop : Stops handles c q wire) (ctx : PublicContext c d)
    (start : erase q = erase q') (pub : PublicWire c d wire y) :
    parse d (y.length/2) q' y = none := by
  have eq := (public_step ctx start pub).1
  rw [stop.failure] at eq
  cases r : parse d (y.length/2) q' y <;> simp_all

theorem erased_seen (h : erase q = erase q') : q.seen = q'.seen := by
  have seen := congrArg Pending.seen h
  exact seen

theorem skipped (c : Context) (q : Pending) (key : Nat) (v : Wire) (unknown : 16 < key) :
    accept c q key v = some q := by simp [accept,unknown]

theorem repeatedExample (c : Context) :
    Stops simple c {} [12,0,17,1,99,12,0] := by
  refine .next (key := 12) (v := []) (xs := [17,1,99,12,0])
    (next := {seen := [12]}) rfl (by simp [simple]) rfl ?_
  refine .next (key := 17) (v := [99]) (xs := [12,0]) (next := {seen := [12]})
    rfl (by simp [simple]) rfl ?_
  exact .rejected (key := 12) (v := []) (xs := []) rfl (by simp [simple]) rfl

end Quic.TPRead.Registered
