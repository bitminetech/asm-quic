import Proofs.QuicOnEEDeferred

namespace Quic.OnEE.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.TPRead (Wire)
open Quic.StreamFree.Registered (wordAt written wordWritten)

def remember (q : Pending) (payload : Wire) : Pending := {q with params := some payload}

variable {q : Pending} {payload xs : Wire} {cur : Address} {b : Buffers} {m t : Bytes}

theorem rememberDeferred (h : Span b m cur (payload ++ xs)) :
    Deferred b m (remember q payload) cur := by
  intro data eq
  change some payload = some data at eq
  cases eq
  exact ⟨xs,h⟩

theorem rememberParams (prior : q.params = none) :
    indicators (remember q payload) = indicators q ||| 2 := by
  obtain ⟨negotiated,params⟩ := q
  change params = none at prior
  subst params
  cases negotiated <;> simp [indicators,remember] <;> decide

theorem rememberAdd (prior : q.params = none) :
    indicators (remember q payload) = indicators q + 2 := by
  obtain ⟨negotiated,params⟩ := q
  change params = none at prior
  subst params
  cases negotiated <;> simp [indicators,remember] <;> decide

theorem rememberSlots {p : Profile} {u v : Bytes}
    (g : Geometry p b) (room : 32 ≤ frame p)
    (prior : q.params = none)
    (lo : u = written m (cell p b 16) cur)
    (hi : v = written u (cell p b 24) (endOf cur payload))
    (flags : t = written v (cell p b 0) (indicators q ||| 2)) :
    Edit p b m t 0 32 ∧ wordAt t (cell p b 0) = indicators (remember q payload) ∧
    wordAt t (cell p b 16) = cur ∧ wordAt t (cell p b 24) = endOf cur payload := by
  have f := Edit.word (i := 0) g (by omega) flags
  have a := Edit.word (i := 16) g (by omega) lo
  have z := Edit.word (i := 24) g (by omega) hi
  have pair : Edit p b m v 16 32 := a.thenEdit z (by decide) (by decide)
  refine ⟨pair.thenEdit f (by decide) (by decide),?_,?_,?_⟩
  · rw [flags,wordWritten,rememberParams prior]
  · rw [f.atWord g (by omega) (by decide),z.atWord g (by omega) (by decide),lo,wordWritten]
  · rw [f.atWord g (by omega) (by decide),hi,wordWritten]

end Quic.OnEE.Registered
