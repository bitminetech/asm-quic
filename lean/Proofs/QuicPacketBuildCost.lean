import Proofs.QuicPacketBuildLift

namespace Quic.PacketBuild.Registered
open Quic.HeapFree.Registered (Event)

theorem costAppend {α : Type} (charge : α → Nat) (xs ys : List (Observation α)) :
    cost charge (xs ++ ys) = cost charge xs + cost charge ys := by
  simp [cost]

theorem costSteps {α : Type} (charge : α → Nat) (es : List Event) :
    cost charge (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [cost] at *; omega

end Quic.PacketBuild.Registered
