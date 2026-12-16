import Proofs.QuicRefAckedLocation

namespace Quic.StreamAcked.Registered
variable {S : Type} {step : S → S → Prop} {x y z : S}

def Forced (step : S → S → Prop) (x y : S) := step x y ∧ ∀ z, step x z → y = z

theorem Path.forget (a : Path (Forced step) x y) : Path step x y := by
  induction a with
  | refl => exact .refl _
  | next one _ ih => exact .next one.1 ih

theorem Path.forced_unique (a : Path (Forced step) x y) (b : Path step x z)
    (endY : ∀ u, ¬ step y u) (endZ : ∀ u, ¬ step z u) : y = z := by
  induction a generalizing z with
  | refl =>
    cases b with
    | refl => rfl
    | next one => exact False.elim (endY _ one)
  | next one rest ih =>
    cases b with
    | refl => exact False.elim (endZ _ one.1)
    | next other tail =>
      cases one.2 _ other
      exact ih tail endY endZ

end Quic.StreamAcked.Registered
