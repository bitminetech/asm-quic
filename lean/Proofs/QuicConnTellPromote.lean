import Proofs.QuicConnTellLift

namespace Quic.ConnTell.Registered
open Quic.Put24.Contract (Profile)

variable {S α β : Type} {cpu : Engine S} {p : Profile} {b : Buffers}
  {c d : Children S} {s t : S}

theorem Route.promote {xs : List (Observation c.Log)}
    (path : Route cpu p b c xs s t) (f : c.Log → d.Log)
    (ok : ∀ k u v, c.run k u v → Compatible c d f k) :
    Route cpu p b d (injectLog f xs) s t := by
  induction path with
  | block path scope =>
    simpa only [injectLog,List.map_map,Function.comp_def] using
      (Route.block (c := d) path scope)
  | call k present entry ran grant unique =>
    obtain ⟨equiv,cert⟩ := ok k _ _ ran
    exact Route.call k present entry ((equiv _ _).mp ran) (cert _ _ _ grant)
      (fun u h => unique u ((equiv _ _).mpr h))
  | append _ _ ih jh =>
    unfold injectLog
    rw [List.map_append]
    exact ih.append jh

end Quic.ConnTell.Registered
