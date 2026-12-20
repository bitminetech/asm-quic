import Proofs.QuicOnEEVisits

namespace Quic.OnEE.Registered

open Quic.Baseline
open Quic.TPRead (Wire Context)

inductive Selection where
  | short
  | mismatch
  | block (visits : Itinerary)

def selection (start : Address) (wire : Wire) : Selection :=
  match word wire with
  | none => .short
  | some (n,body) =>
    if n = body.length then .block (walk (n/4) {} (start+2) body)
    else .mismatch

def pointer (start : Address) : Selection → Address
  | .block path => finalMark start path
  | _ => start

theorem public_selection {c d : Context} {xs ys : Wire}
    (same : PublicMessage c d xs ys) (start : Address) :
    selection start xs = selection start ys := by
  cases same with
  | short _ l r => simp only [selection,l,r]
  | body l r size valid =>
    simp only [selection,l,r,← size]
    split
    · next eq => rw [public_walk (p := {}) (q := {}) (valid eq) ⟨rfl,.empty⟩]
    · rfl

theorem wordShort {xs : Wire} (h : word xs = none) : xs.length < 2 := by
  match xs with
  | [] | [_] => simp
  | _ :: _ :: _ => contradiction

theorem selectionSize {start : Address} {wire : Wire} {path : Itinerary}
    (eq : selection start wire = .block path) :
    path.length ≤ wire.length / 4 + 1 := by
  unfold selection at eq
  split at eq
  · contradiction
  next n body read =>
    split at eq
    · next valid =>
      cases eq
      obtain ⟨_,_,rfl,_⟩ := word_read read
      have h := walk_length (n/4) {} (start+2) body
      simp only [List.length_cons]
      omega
    · contradiction

end Quic.OnEE.Registered
