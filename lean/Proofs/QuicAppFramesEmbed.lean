import Proofs.QuicAppFramesLift

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
variable {b : Buffers}
variable {S α β : Type} {cpu : Engine S} {p : Profile} {s u : S} {c : Children S}
  {xs : List (Observation c.Log)}

theorem Route.only (run : Route cpu p b c xs s u) (permit : Callee → Prop)
    (allowed : ∀ k s t, c.run k s t → permit k) : OnlyCalls permit xs := by
  induction run with
  | block => exact .steps _ _
  | call k _ _ go _ _ =>
    intro j x hit
    simp only [List.mem_singleton,Observation.nested.injEq] at hit
    exact hit.1.symm ▸ allowed k _ _ go
  | append _ _ left right => exact left.append right

theorem costRelabel (f : α → β) (charge : α → Nat) (next : β → Nat)
    (agree : ∀ x, next (f x) = charge x) (ys : List (Observation α)) :
    cost next (ys.map (relabel f)) = cost charge ys := by
  unfold cost
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  cases x with
  | step => rfl
  | nested => exact agree _

end Quic.AppFrames.Registered
