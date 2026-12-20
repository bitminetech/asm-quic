import Proofs.QuicAppFramesRoute

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)

variable {S α β : Type} {cpu : Engine S} {p : Profile} {b : Buffers}
    {c d : Children S} {s t : S} {log : List (Observation c.Log)}

def relabel (f : α → β) : Observation α → Observation β
  | .step e => .step e
  | .nested k x => .nested k (f x)

theorem relabelSteps (f : α → β) (es : List Event) :
    (es.map Observation.step).map (relabel f) = es.map Observation.step := by
  rw [List.map_map];rfl

def OnlyCalls (permit : Callee → Prop) (xs : List (Observation α)) :=
  ∀ k x, Observation.nested k x ∈ xs → permit k

theorem OnlyCalls.steps (permit : Callee → Prop) (es : List Event) :
    OnlyCalls (α := α) permit (es.map Observation.step) := by
  intro k x mem
  simp at mem

theorem OnlyCalls.append {permit : Callee → Prop} {xs ys : List (Observation α)}
    (left : OnlyCalls permit xs) (right : OnlyCalls permit ys) :
    OnlyCalls permit (xs ++ ys) :=
  fun k x mem => (List.mem_append.mp mem).elim (left k x) (right k x)

theorem Route.liftCalls (run : Route cpu p b c log s t)
    (f : c.Log → d.Log) {permit : Callee → Prop}
    (allowed : OnlyCalls permit log)
    (runs : ∀ k, permit k → ∀ s t, c.run k s t ↔ d.run k s t)
    (scope : ∀ k, permit k → ∀ s t x, c.witness k s t x → d.witness k s t (f x)) :
    Route cpu p b d (log.map (relabel f)) s t := by
  induction run with
  | block path safe => rw [relabelSteps];exact .block path safe
  | call k present pc fetched granted unique =>
    have ok := allowed k _ List.mem_cons_self
    exact .call k present pc ((runs k ok _ _).mp fetched)
      (scope k ok _ _ _ granted) (fun _ h => unique _ ((runs k ok _ _).mpr h))
  | append _ _ first last =>
    rw [List.map_append]
    exact .append (first (fun k x mem => allowed k x (List.mem_append_left _ mem)))
      (last (fun k x mem => allowed k x (List.mem_append_right _ mem)))

theorem Route.useWriter {x : c.Log} (run : Route cpu p b c [.nested .stream x] s t)
    (f : c.Log → d.Log)
    (runs : ∀ s t, c.run .stream s t ↔ d.run .stream s t)
    (scope : ∀ s t x, c.witness .stream s t x → d.witness .stream s t (f x)) :
    Route cpu p b d [.nested .stream (f x)] s t := by
  exact run.liftCalls (d := d) f (permit := fun k => k = .stream)
    (by intro k y hit; simp at hit; exact hit.1)
    (by rintro k rfl;exact runs) (by rintro k rfl;exact scope)

end Quic.AppFrames.Registered
