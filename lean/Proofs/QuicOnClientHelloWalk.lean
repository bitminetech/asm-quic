import Proofs.QuicOnClientHelloVisit

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.TPRead (Wire Context)
open Quic.OnEE (extension extension_size)

structure Walker (α : Type) where
  stop : List (Observation (MatchLog α))
  broken : Address → Nat → List (Observation (MatchLog α))
  visit : Address → Nat → Offers → Nat → Wire → List (Observation (MatchLog α))

/-- Position of the last transport parameters encountered in the block.
    On successful scans there is at most one such extension. -/
def parameterMark : Nat → Address → Address → Wire → Address
  | _, _, prior, [] => prior
  | 0, _, prior, _::_ => prior
  | n+1, cur, prior, x::xs =>
    match extension (x::xs) with
    | none => prior
    | some (tag,v,ys) =>
      parameterMark n (endOf (cur+4) v) (if tag = 57 then cur+4 else prior) ys

theorem publicMark {c d : Context} {x y : Wire} (same : PublicBlock c d x y)
    (n : Nat) (cur prior : Address) :
    parameterMark n cur prior x = parameterMark n cur prior y := by
  induction same generalizing n cur prior with
  | @stop a b size _ l r =>
    cases a <;> cases b <;> simp at size <;> cases n <;> simp [parameterMark,l,r]
  | @next a b tag u v xs ys l r size rel tail ih =>
    cases a with
    | nil => contradiction
    | cons _ _ =>
      cases b with
      | nil => contradiction
      | cons _ _ =>
        cases n with
        | zero => rfl
        | succ n =>
          simp only [parameterMark,l,r,endOf,size]
          exact ih _ _ _

namespace Walker

variable {α : Type} (w : Walker α)

def log : Nat → Address → Nat → Offers → Wire → List (Observation (MatchLog α))
  | _, _, _, _, [] => w.stop
  | 0, cur, _, _, x::xs => w.broken cur (x::xs).length
  | n+1, cur, off, q, x::xs =>
    match extension (x::xs) with
    | none => w.broken cur (x::xs).length
    | some (tag,v,ys) =>
      w.visit cur off q tag v ++
      match offer q tag (off+4) v with
      | none => []
      | some next => log n (endOf (cur+4) v) (off+4+v.length) next ys

def Public : Prop :=
  ∀ {c d : Context} {p q : Offers} {tag : Nat} {v u : Wire},
    PublicValue c d tag v u → PublicOffers c d p q → ∀ cur off,
      w.visit cur off p tag v = w.visit cur off q tag u

theorem paired (safe : w.Public) {c d : Context} {x y : Wire} {p q : Offers}
    (same : PublicBlock c d x y) (seen : PublicOffers c d p q) (n : Nat) (cur : Address) (off : Nat) :
    w.log n cur off p x = w.log n cur off q y := by
  induction same generalizing n cur off p q with
  | @stop a b size _ l r =>
    cases a <;> cases b <;> simp at size
    · cases n <;> rfl
    · cases n <;> simp [log,l,r,size]
  | @next a b tag u v xs ys l r size rel tail ih =>
    have len := (PublicBlock.next l r size rel tail).size
    cases a with
    | nil => contradiction
    | cons _ _ =>
      cases b with
      | nil => contradiction
      | cons _ _ =>
        cases n with
        | zero => rw [log,log,len]
        | succ n =>
          have linked := public_offer rel seen (off+4)
          simp only [log,l,r,safe rel seen cur off,endOf,size]
          generalize offer p tag (off+4) u = left at linked ⊢
          generalize offer q tag (off+4) v = right at linked ⊢
          cases linked with
          | none => rfl
          | both before => exact congrArg (_ ++ ·) (ih before n _ _)

structure Bounded (count : α → Nat) : Prop where
  stop : cost (matchCharge count) w.stop ≤ 4
  broken : ∀ cur n, cost (matchCharge count) (w.broken cur n) ≤ 160
  visit : ∀ cur off q tag v,
    cost (matchCharge count) (w.visit cur off q tag v) ≤ 32*v.length + 448

theorem bound {count : α → Nat} (budget : w.Bounded count) (n : Nat) (cur : Address)
    (off : Nat) (q : Offers) (xs : Wire) :
    cost (matchCharge count) (w.log n cur off q xs) ≤ 112*xs.length + 160 := by
  induction n generalizing cur off q xs with
  | zero =>
    cases xs with
    | nil => exact Nat.le_trans budget.stop (by decide)
    | cons x xs => exact Nat.le_trans (budget.broken cur _) (by omega)
  | succ n ih =>
    cases xs with
    | nil => exact Nat.le_trans budget.stop (by decide)
    | cons x xs =>
      rw [log]
      cases read : extension (x::xs) with
      | none => exact Nat.le_trans (budget.broken cur _) (by omega)
      | some info =>
        obtain ⟨tag,v,ys⟩ := info
        have size := extension_size read
        simp only [costAppend]
        have start := budget.visit cur off q tag v
        cases choice : offer q tag (off+4) v with
        | none =>
          simp only [show cost (matchCharge count) [] = 0 from rfl]
          omega
        | some next =>
          exact Nat.le_trans (Nat.add_le_add start (ih _ _ next ys)) (by omega)

end Walker
end Quic.OnClientHello.Registered
