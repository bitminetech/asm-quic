import Proofs.QuicOnCRHistory
import Proofs.QuicOnCRVector

namespace Quic.OnCR
open Registered
open EthLib.Networking.Quic.Tls Wire
open Quic.HeapAlloc (Bytes)
open Quic.SigalgsOk (uint16 uint16_bound containsP256)

variable {b : Buffers} {r s : Bytes} {i z a v k n p d : Nat}

variable {xs : List UInt8} {q : CodePoint}

def checkKind (v : Nat) (e : Extension) :=
  if e.kind.val = 13 then schemes e
  else if forbidden e.kind.val then illegal else v

theorem choose_kind (x : Slice r (i+4) xs) (y : q.val = 13 → Slice s (i+4) xs)
    (endAt : i + 4 + xs.length = n) (hi : n ≤ b.stop) (cap : b.stop ≤ 4080) :
    Walk b r s (.typeOf i z a v q.val n)
      (.next z a (checkKind v ⟨q,xs.toByteArray⟩) n) (xs.length+6) := by
  have small : q.val < 65536 := q.isLt
  have step := Hop.typeOf (b := b) (r := r) (s := s) (z := z) (a := a)
    (i := i) (v := v) (n := n) (k := q.val) (by omega)
  have len : xs.length ≤ 65535 := by omega
  change Walk _ _ _ _ (.next z a (if q.val = 13 then schemes ⟨q,xs.toByteArray⟩
    else if forbidden q.val then illegal else v) n) _
  by_cases sig : q.val = 13
  · rw [if_pos sig] at step ⊢
    have ht : q = 13 := Fin.ext sig
    have eq : schemes ⟨q,xs.toByteArray⟩ = signature xs := by
      rw [ht, signature_correct _ len]
    rw [eq]
    exact ((Walk.step step).append (walk_signature x (y sig) endAt hi cap)).bound (by omega)
  rw [if_neg sig] at step ⊢
  have check := step.thenHop (.limit (by omega))
  by_cases big : 57 < q.val
  · rw [if_pos big] at check
    have ok : forbidden q.val = false := by simp [forbidden, Nat.not_le.mpr big]
    rw [ok, if_neg (by decide)]
    exact check.bound (by omega)
  rw [if_neg big] at check
  have mask := check.thenHop (.mask (by omega))
  by_cases forbiddenHere : forbidden q.val = true
  · rw [if_pos forbiddenHere] at mask ⊢
    exact (mask.thenHop .duplicate).bound (by omega)
  · rw [if_neg forbiddenHere] at mask ⊢
    exact (mask.thenHop .keep).bound (by omega)

theorem check_field {prior : List Extension} (history : History b r s a i prior)
    (x : Slice r (i+4) xs) (y : q.val = 13 → Slice s (i+4) xs)
    (endAt : i + 4 + xs.length = n) (hi : n ≤ b.stop) (cap : b.stop ≤ 4080)
    (small : v ≤ 131072) :
    Walk b r s (.skip i z a v q.val n)
      (.next z a (advance v ((kinds prior).contains q) ⟨q,xs.toByteArray⟩) n)
      (3 * prior.length + xs.length + 10) := by
  have step := Hop.skip (b := b) (r := r) (s := s) (z := z) (a := a)
    (i := i) (v := v) (n := n) (k := q.val) small
  unfold advance
  by_cases bad : v = illegal
  · rw [if_pos bad] at step ⊢
    subst v
    exact (Walk.step step).bound (by omega)
  rw [if_neg bad] at step ⊢
  have scan := (step.thenHop .beginScan).append (scan_prefix q history (by omega))
  by_cases found : (kinds prior).contains q = true
  · rw [if_pos found] at scan ⊢
    exact (scan.thenHop .duplicate).bound (by omega)
  rw [if_neg found] at scan ⊢
  have place := scan.thenHop (.place small)
  by_cases trailing : v = 1
  · rw [if_pos trailing] at place ⊢
    subst v
    exact place.bound (by omega)
  rw [if_neg trailing] at place ⊢
  exact (place.append (choose_kind x y endAt hi cap)).bound (by omega)

theorem pending_le (t c : Bool) (xs : List Extension) : pending t c xs ≤ 131072 := by
  have hs : ∀ v, selected v ≤ 131072 := by
    intro v
    cases v with
    | none => decide
    | some e =>
      simp only [selected, schemes]
      split <;> try split
      all_goals decide
  unfold pending
  repeat' first | split | exact hs _ | decide

end Quic.OnCR
