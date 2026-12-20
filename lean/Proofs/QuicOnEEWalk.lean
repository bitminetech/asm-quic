import Proofs.QuicOnEEPublic
import Proofs.QuicOnEERemember

namespace Quic.OnEE.Registered
open Quic.Baseline
open Quic.TPRead (Wire Context PublicWire)

/-- Public choices used to reconstruct the nested machine traces. No
    transport-parameter payload or unknown-extension data is recorded. -/
inductive Visit where
  | noProtocol
  | noParameters
  | ready
  | broken (remaining : Nat)
  | skip
  | parameters
  | repeatedParameters
  | wrongSize
  | invalid (value : Wire) (size : value.length = 9)
  | repeated (value : Wire) (size : value.length = 9)
  | negotiated (value : Wire) (size : value.length = 9)

def closeVisit (q : Pending) : Visit :=
  if q.negotiated then (if q.params.isSome then .ready else .noParameters)
  else .noProtocol

def visit (q : Pending) (tag : Nat) (value : Wire) : Visit :=
  if tag = 16 then
    if size : value.length = 9 then
      if AlpnLibp2p.offersLibp2p value then
        if q.negotiated then .repeated value size else .negotiated value size
      else .invalid value size
    else .wrongSize
  else if tag = 57 then
    if q.params.isSome then .repeatedParameters else .parameters
  else .skip

abbrev Itinerary := List (Address × Visit)

def walk : Nat → Pending → Address → Wire → Itinerary
  | _, q, cur, [] => [(cur,closeVisit q)]
  | 0, _, cur, b :: bs => [(cur,.broken (b::bs).length)]
  | n+1, q, cur, b :: bs =>
    match extension (b :: bs) with
    | none => [(cur,.broken (b::bs).length)]
    | some (tag, value, rest) =>
      (cur,visit q tag value) ::
        match accept q tag value with
        | .error _ => []
        | .ok p => walk n p (endOf (cur+4) value) rest

variable {c d : Context} {p q : Pending} {a b : Wire}

theorem sameVisits (h : PublicPending c d p q) :
    closeVisit p = closeVisit q ∧
    ∀ tag v w, (tag = 16 → v = w) → visit p tag v = visit q tag w := by
  have bits : p.params.isSome = q.params.isSome := by
    have same := h.2
    generalize p.params = x at same ⊢
    generalize q.params = y at same ⊢
    cases same <;> rfl
  refine ⟨by rw [closeVisit,closeVisit,h.1,bits],?_⟩
  intro tag v w eq
  by_cases alpn : tag = 16
  · rw [eq alpn,visit,visit,h.1,bits]
  · simp only [visit,if_neg alpn,bits]

theorem public_walk (same : PublicBlock c d a b) (seen : PublicPending c d p q)
    (n : Nat) (cur : Address) : walk n p cur a = walk n q cur b := by
  induction same generalizing n p q cur with
  | @stop a b size _ l r =>
    cases a <;> cases b <;> simp at size
    · cases n <;> simp only [walk,(sameVisits seen).1]
    · cases n <;> simp [walk,l,r,size]
  | @next a b tag v w xs ys l r size alpn tp tail ih =>
    have length := (PublicBlock.next l r size alpn tp tail).size
    have paired := public_accept seen alpn tp
    have eq := (sameVisits seen).2 tag v w alpn
    cases a with
    | nil => contradiction
    | cons _ _ =>
      cases b with
      | nil => contradiction
      | cons _ _ =>
        cases n with
        | zero => simp only [walk,length]
        | succ n =>
          simp only [walk,l,r,eq,endOf,size]
          generalize accept p tag v = u at paired ⊢
          generalize accept q tag w = z at paired ⊢
          cases paired with
          | accepted h => exact congrArg (List.cons _) (ih h n _)
          | rejected => rfl

theorem walk_length (n : Nat) (q : Pending) (cur : Address) (xs : Wire) :
    (walk n q cur xs).length ≤ n+1 := by
  induction n generalizing q cur xs with
  | zero => cases xs <;> simp [walk]
  | succ n ih =>
    cases xs with
    | nil => simp [walk]
    | cons b bs =>
      rw [walk]
      split
      · simp
      · rw [List.length_cons]
        split
        · simp
        · exact Nat.succ_le_succ (ih _ _ _)

end Quic.OnEE.Registered
