import Proofs.QuicFramesOutLift

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)

variable {S α β : Type} {cpu : Engine S} {p : Profile} {b : Buffers}
    {c d : Children S} {s t : S} {log : List (Observation c.Log)}


theorem Route.inject (run : Route cpu p b c log s t)
    (f : c.Log → d.Log)
    (runs : ∀ k x y, c.run k x y → (∀ u, c.run k x u ↔ d.run k x u))
    (scope : ∀ k x y e, c.run k x y → c.witness k x y e → d.witness k x y (f e)) :
    Route cpu p b d (log.map (relabel f)) s t := by
  induction run with
  | block path safe => rw [relabelSteps];exact .block path safe
  | call k present pc fetched granted unique =>
    have eq := runs k _ _ fetched
    exact .call k present pc ((eq _).mp fetched)
      (scope k _ _ _ fetched granted) (fun _ h => unique _ ((eq _).mpr h))
  | append _ _ first last =>
    rw [List.map_append]
    exact .append first last

end Quic.FramesOut.Registered
