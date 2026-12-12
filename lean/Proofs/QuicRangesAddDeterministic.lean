import Expected.QuicRangesAddBaseline

namespace Quic.RangesAdd.Registered

open Quic.CrxTouches.Registered (Obs Chain)

private def Deterministic {S : Type} (step : S → Obs → S → Prop) : Prop :=
  ∀ {s t u left right}, step s left t → step s right u → left = right ∧ t = u

/-- A successful fetched execution fixes all possible finite prefixes from the
    same initial machine state if completion has no outgoing step. -/
theorem prefix_of_complete {S : Type} {step : S → Obs → S → Prop} {done : S → Prop}
    (det : Deterministic step) (stop : ∀ s, done s → ∀ o t, ¬ step s o t)
    {s t u : S} {completeTrace candidate : List Obs}
    (full : Chain step s completeTrace t) (complete : done t)
    (part : Chain step s candidate u) :
    ∃ tail, completeTrace = candidate ++ tail ∧ Chain step u tail t := by
  induction full generalizing u candidate with
  | nil s =>
    cases part with
    | nil _ => exact ⟨[], rfl, .nil s⟩
    | next head _ => exact False.elim (stop s complete _ _ head)
  | next head rest ih =>
    cases part with
    | nil _ => exact ⟨_, rfl, .next head rest⟩
    | next nextHead nextRest =>
      obtain ⟨eqObs, eqState⟩ := det head nextHead
      subst eqObs
      subst eqState
      obtain ⟨tail, eq, run⟩ := ih complete nextRest
      exact ⟨tail, congrArg (List.cons _) eq, run⟩

/-- Two completed fetched runs must agree on their observations and final state. -/
theorem complete_unique {S : Type} {step : S → Obs → S → Prop} {done : S → Prop}
    (det : Deterministic step) (stop : ∀ s, done s → ∀ o t, ¬ step s o t)
    {s t u : S} {left right : List Obs}
    (first : Chain step s left t) (leftDone : done t)
    (second : Chain step s right u) (rightDone : done u) : left = right ∧ t = u := by
  obtain ⟨tail, eq, run⟩ := prefix_of_complete (step := step) (done := done) det stop first leftDone second
  cases run with
  | nil _ => exact ⟨by simpa using eq, rfl⟩
  | next head _ => exact False.elim (stop u rightDone _ _ head)

theorem chain_append {S : Type} {step : S → Obs → S → Prop} {a b c : S}
    {front back : List Obs} (first : Chain step a front b) (second : Chain step b back c) :
    Chain step a (front ++ back) c := by
  induction first with
  | nil => exact second
  | next head _ ih => exact .next head (ih second)

end Quic.RangesAdd.Registered
