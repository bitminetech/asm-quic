import Proofs.QuicOnEERemaining

namespace Quic.OnEE.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.TPRead (Wire)

def indicators (q : Pending) : Address :=
  (if q.negotiated then 1 else 0) + (if q.params.isSome then 2 else 0)

def endOf (start : Address) (xs : Wire) := start + BitVec.ofNat 64 xs.length

/-- Keep the original position of the transport parameters. The trailing
    bytes serve only to locate the slice within the complete input. -/
def Deferred (b : Buffers) (m : Bytes) (q : Pending) (mark : Address) : Prop :=
  ∀ xs, q.params = some xs → ∃ tail, Span b m mark (xs ++ tail)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {cur mark : Address}
  {q : Pending} {xs ys : Wire}

theorem Deferred.preserved (h : Deferred b m q mark) (g : Geometry p b)
    (same : Unpublished p b m t) : Deferred b t q mark := by
  intro xs eq
  obtain ⟨tail,span⟩ := h xs eq
  exact ⟨tail,span.preserved g same⟩

theorem Unpublished.trans (h : Unpublished p b m t) (k : Unpublished p b t u) :
    Unpublished p b m u :=
  fun v hs ha => (k v hs ha).trans (h v hs ha)

theorem DecoderChange.kept (h : DecoderChange p b m t) : Unpublished p b m t :=
  fun v hs _ => h.outside v hs

theorem Span.endOf_nat (h : Span b m cur (xs ++ ys)) :
    (endOf cur xs).toNat = cur.toNat + xs.length := by
  have := h.last
  rw [List.length_append] at this
  rw [endOf,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem Span.done (h : Span b m cur xs) : b.stop.toNat ≤ cur.toNat ↔ xs = [] := by
  have := h.last
  rw [← List.length_eq_zero_iff]
  omega

end Quic.OnEE.Registered
