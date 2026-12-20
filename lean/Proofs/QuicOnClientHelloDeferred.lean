import Proofs.QuicOnClientHelloCiphers
import Proofs.QuicOnClientHelloRemaining

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.TPRead (Wire)

def indicators (q : Offers) : Address :=
  (if q.tls13 then 1 else 0) ||| (if q.cipher then 2 else 0) |||
  (if q.signature then 4 else 0) ||| (if q.alpn then 8 else 0) |||
  (if q.params.isSome then 16 else 0) ||| (if q.x25519 then 32 else 0) |||
  (if q.p256 then 64 else 0) ||| (if q.share.isSome then 128 else 0)

def initialOffers (values : List Nat) : Offers := {cipher := values.contains 4865}

theorem initialMask (values : List Nat) :
    indicators (initialOffers values) = cipherMask 0 values := by
  unfold cipherMask indicators initialOffers
  cases values.contains 4865 <;> rfl

def chosenKey (b : Buffers) (q : Offers) : Address :=
  match q.share with
  | none => 0
  | some key => b.start + BitVec.ofNat 64 key.offset

def chosenGroup (q : Offers) : Address :=
  match q.share with
  | none => 0
  | some key => BitVec.ofNat 64 key.group

def tagSlot (p : Profile) := decoderEnd p
def paramSlot (p : Profile) := tagSlot p + 8

theorem parametersFit (p : Profile) : paramSlot p + 16 ≤ frame p := by cases p <;> decide

def endOf (start : Address) (xs : Wire) := start + BitVec.ofNat 64 xs.length

/-- Keep the original position of the transport parameters. The trailing
    bytes serve only to locate the slice within the complete input. -/
def Deferred (b : Buffers) (m : Bytes) (q : Offers) (mark : Address) : Prop :=
  ∀ xs, q.params = some xs → ∃ tail, Span b m mark (xs ++ tail)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {cur mark : Address}
  {q : Offers} {xs ys : Wire}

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

end Quic.OnClientHello.Registered
