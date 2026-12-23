import Models.AsmCrypto.Bounded
open Lean Elab Tactic

namespace Crypto.Bounded

private theorem peel {n : Nat} (x : Fin n) (k : Nat) (ok : k < n)
    (lt : x.val < k+1) : x = ⟨k,ok⟩ ∨ x.val < k := by
  rw [Fin.ext_iff]
  change x.val = k ∨ x.val < k
  omega

/-- Enumerate a finite index with closed proofs of its bounds. -/
elab "finite_cases " x:ident : tactic => focus <| withMainContext do
  let type ← Meta.whnf (← (← getFVarId x).getType)
  unless type.isAppOf ``Fin do throwError "expected a finite index"
  let mut v ← Meta.whnf type.appArg!
  let mut i := 0
  while v.isAppOf ``Nat.succ do
    i := i+1
    v ← Meta.whnf v.appArg!
  let some n := v.rawNatLit? | throwError "expected concrete bound"
  let n := n+i
  let mut hyp := mkIdent (← mkFreshUserName `bound)
  evalTactic (← `(tactic| have $hyp:ident := Fin.isLt $x:ident))
  let mut rest ← getMainGoal
  let mut gs := #[]
  for step in [:n] do
    let k := Syntax.mkNumLit (toString (n-1-step))
    let d := mkIdent (← mkFreshUserName `smaller)
    setGoals [rest]
    evalTactic (← `(tactic| rcases peel $x:ident $k (by decide) $hyp with rfl | $d:ident))
    let [one,two] ← getGoals | throwError "failed to split bound"
    hyp := d
    setGoals [one]
    evalTactic (← `(tactic| (subst $x:ident; try simp only [Fin.val_mk])))
    gs := gs ++ (← getGoals).toArray
    rest := two
  setGoals [rest]
  evalTactic (← `(tactic| omega))
  setGoals gs.reverse.toList

theorem val2 {n : Nat} [NeZero n] : (2 : Fin n).val = 2 % n := rfl
theorem val3 {n : Nat} [NeZero n] : (3 : Fin n).val = 3 % n := rfl
theorem val4 {n : Nat} [NeZero n] : (4 : Fin n).val = 4 % n := rfl
theorem val5 {n : Nat} [NeZero n] : (5 : Fin n).val = 5 % n := rfl
theorem val6 {n : Nat} [NeZero n] : (6 : Fin n).val = 6 % n := rfl
theorem val7 {n : Nat} [NeZero n] : (7 : Fin n).val = 7 % n := rfl
theorem val8 {n : Nat} [NeZero n] : (8 : Fin n).val = 8 % n := rfl
theorem val9 {n : Nat} [NeZero n] : (9 : Fin n).val = 9 % n := rfl
theorem val10 {n : Nat} [NeZero n] : (10 : Fin n).val = 10 % n := rfl
theorem val11 {n : Nat} [NeZero n] : (11 : Fin n).val = 11 % n := rfl
theorem val12 {n : Nat} [NeZero n] : (12 : Fin n).val = 12 % n := rfl
theorem val13 {n : Nat} [NeZero n] : (13 : Fin n).val = 13 % n := rfl
theorem val14 {n : Nat} [NeZero n] : (14 : Fin n).val = 14 % n := rfl
theorem val15 {n : Nat} [NeZero n] : (15 : Fin n).val = 15 % n := rfl
theorem val16 {n : Nat} [NeZero n] : (16 : Fin n).val = 16 % n := rfl

end Crypto.Bounded
