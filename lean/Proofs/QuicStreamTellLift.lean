import Expected.QuicStreamTellExecution

namespace Quic.StreamTell.Registered
open Quic.Put24.Contract (Profile)

variable {S α β : Type} {cpu : Engine S} {p : Profile} {b : Buffers}
  {c d : Children S} {s t : S}

def injectLog (f : α → β) (es : List (Observation α)) : List (Observation β) :=
  es.map (fun x => match x with
    | .step e => .step e
    | .nested k log => .nested k (f log))

def Compatible (c d : Children S) (f : c.Log → d.Log) (k : Callee) : Prop :=
  (∀ u v, c.run k u v ↔ d.run k u v) ∧
  ∀ u v e, c.witness k u v e → d.witness k u v (f e)

theorem Route.inject {xs : List (Observation c.Log)}
    (path : Route cpu p b c xs s t) (f : c.Log → d.Log)
    (ok : ∀ k log, Observation.nested k log ∈ xs → Compatible c d f k) :
    Route cpu p b d (injectLog f xs) s t := by
  induction path with
  | block path scope =>
    simpa only [injectLog,List.map_map,Function.comp_def] using
      (Route.block (c := d) path scope)
  | call k present entry ran grant unique =>
    obtain ⟨equiv,cert⟩ := ok k _ (List.mem_singleton_self _)
    exact Route.call k present entry ((equiv _ _).mp ran) (cert _ _ _ grant)
      (fun u h => unique u ((equiv _ _).mpr h))
  | append _ _ ih jh =>
    unfold injectLog
    rw [List.map_append]
    exact (ih (fun k e h => ok k e (List.mem_append_left _ h))).append
      (jh (fun k e h => ok k e (List.mem_append_right _ h)))

theorem costInject (f : α → β) (count : β → Nat) (es : List (Observation α)) :
    cost count (injectLog f es) = cost (count ∘ f) es := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    cases a <;> simp only [cost,injectLog,List.map_cons,List.sum_cons,Function.comp_apply] at * <;>
      rw [ih]

end Quic.StreamTell.Registered
