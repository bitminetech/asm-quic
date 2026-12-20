import Reference.QuicOnClientHello
import Proofs.QuicOnEE

namespace Quic.OnClientHello
open Quic.TPRead (Wire Context)
open Quic.OnEE (extension extension_size word word_read)

set_option maxHeartbeats 1000000

theorem byte_read {wire rest : Wire} {n : Nat} (h : byte wire = some (n,rest)) :
    ∃ b, wire = b :: rest ∧ Rd8.reference 1 b = some n ∧ n < 256 := by
  cases wire with
  | nil => contradiction
  | cons b xs =>
    simp [byte,Rd8.reference] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨b,rfl,rfl,by simpa using EthLib.Base.ByteOrder.ofBE_lt [b]⟩

theorem pairs_length {wire : Wire} {values : List Nat} (h : pairs wire = some values) :
    wire.length = 2 * values.length := by
  match wire with
  | [] => simp [pairs] at h;subst values;rfl
  | [_] => contradiction
  | a :: b :: tail =>
    cases e : pairs tail with
    | none => simp [pairs,e,Rd16.reference] at h
    | some xs =>
      have bound := pairs_length e
      simp [pairs,e,Rd16.reference] at h
      subst values
      simp only [List.length_cons]
      omega
termination_by wire.length

theorem sharesEnough (wire : Wire) (off : Nat) (p : Option Share) (n m : Nat)
    (hn : wire.length / 4 ≤ n) (hm : wire.length / 4 ≤ m) :
    shares n off p wire = shares m off p wire := by
  induction n generalizing wire off p m with
  | zero =>
    cases wire with
    | nil => cases m <;> rfl
    | cons b bs =>
      cases m with
      | zero => rfl
      | succ m =>
        cases e : extension (b :: bs) with
        | none => simp [shares,e]
        | some x =>
          obtain ⟨tag,v,rest⟩ := x
          have := extension_size e
          omega
  | succ n ih =>
    cases wire with
    | nil => cases m <;> rfl
    | cons b bs =>
      cases e : extension (b :: bs) with
      | none => cases m <;> simp [shares,e]
      | some x =>
        obtain ⟨tag,v,rest⟩ := x
        have := extension_size e
        cases m with
        | zero => omega
        | succ m =>
          simpa [shares,e] using ih rest (off+4+v.length)
            (choose p tag (off+4) v.length) m (by omega) (by omega)

theorem enough (wire : Wire) (off : Nat) (p : Offers) (n m : Nat)
    (hn : wire.length / 4 ≤ n) (hm : wire.length / 4 ≤ m) :
    scan n off p wire = scan m off p wire := by
  induction n generalizing wire off p m with
  | zero =>
    cases wire with
    | nil => cases m <;> rfl
    | cons b bs =>
      cases m with
      | zero => rfl
      | succ m =>
        cases e : extension (b :: bs) with
        | none => simp [scan,e]
        | some x =>
          obtain ⟨tag,v,rest⟩ := x
          have := extension_size e
          omega
  | succ n ih =>
    cases wire with
    | nil => cases m <;> rfl
    | cons b bs =>
      cases e : extension (b :: bs) with
      | none => cases m <;> simp [scan,e]
      | some x =>
        obtain ⟨tag,v,rest⟩ := x
        have := extension_size e
        cases m with
        | zero => omega
        | succ m =>
          cases a : offer p tag (off+4) v with
          | none => simp [scan,e,a]
          | some q => simpa [scan,e,a] using ih rest (off+4+v.length) q m (by omega) (by omega)

theorem rollback (c : Context) (retry : Bool) (s : State) (wire : Wire)
    (h : (reference c retry s wire).1 ≠ 0) : (reference c retry s wire).2 = s := by
  unfold reference at *
  cases read : prepare retry wire with
  | error => rfl
  | ok pair =>
    obtain ⟨choice,payload⟩ := pair
    rw [read] at h
    simp only at h ⊢
    split
    · rename_i good
      simp [good] at h
    · rfl

theorem publishes (c : Context) (retry : Bool) (s : State) (wire : Wire)
    {choice : Selection} {payload : Wire} (ok : prepare retry wire = .ok (choice,payload))
    (valid : (TPRead.reference c s.transport payload).1 = 0) :
    reference c retry s wire = (0,⟨(TPRead.reference c s.transport payload).2,some choice⟩) := by
  simp only [reference,ok,valid,if_true]

theorem noSecondRetry (q : Offers) (g : Nat) : selectGroup true q ≠ .ok (.retry g) := by
  cases eq : q.share <;> simp [selectGroup,eq] <;> intro h <;> cases h

end Quic.OnClientHello
