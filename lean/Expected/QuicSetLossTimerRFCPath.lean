import Expected.QuicSetLossTimerRFCArtifact

namespace Quic.SetLossTimer.RFC9002
open Quic.PTOPeriod (Word)

/-- Native execution ends on the first transfer to the incoming continuation.
The transition has no reference, observation or postcondition arguments. -/
inductive Prefix {S : Type} (advance : S → Option S) (stop : S → Prop) : S → S → Prop where
  | done (s) : Prefix advance stop s s
  | next {s t u} : ¬ stop s → advance s = some t → Prefix advance stop t u →
      Prefix advance stop s u

theorem Prefix.trans {S : Type} {advance : S → Option S} {stop : S → Prop} {s t u : S}
    (a : Prefix advance stop s t) (b : Prefix advance stop t u) : Prefix advance stop s u := by
  induction a with
  | done => exact b
  | next active step _ ih => exact .next active step (ih b)

def First {S : Type} (advance : S → Option S) (stop : S → Prop) (s t : S) : Prop :=
  Prefix advance stop s t ∧ stop t

theorem First.unique {S : Type} {advance : S → Option S} {stop : S → Prop} {s t u : S}
    (a : First advance stop s t) (b : First advance stop s u) : t = u := by
  obtain ⟨path, endA⟩ := a
  obtain ⟨other, endB⟩ := b
  induction path with
  | done =>
    cases other with
    | done => rfl
    | next active => exact (active endA).elim
  | next active step _ ih =>
    cases other with
    | done => exact (active endB).elim
    | next _ step' tail =>
      cases Option.some.inj (step.symm.trans step')
      exact ih endA tail

/-- The three linked timer bodies fit in 464 bytes. The first RV64 loss
    continuation is at +472, inside the wider decoder dispatch interval.
    The execution proofs bound every actual instruction before the return. -/
def Outside (base space period ret : Word) : Prop :=
  464 ≤ (ret - base).toNat ∧ 64 ≤ (ret - space).toNat ∧ 192 ≤ (ret - period).toNat

end Quic.SetLossTimer.RFC9002
