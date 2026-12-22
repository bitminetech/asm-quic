import Lean.Elab.Tactic.RCases
import Lean.Elab.Tactic.Omega
open Lean Elab Tactic

namespace Crypto.Bounded

theorem casesBelow (n i : Nat) (h : i < n+1) : i = n ∨ i < n := by omega

elab "bounded_cases " x:ident : tactic => focus <| withMainContext do
  let e ← getFVarId x
  for decl in ← getLCtx do
    let type := decl.type
    if type.isAppOfArity ``LT.lt 4 && type.getAppArgs[2]! == mkFVar e then
      let mut v ← Meta.whnf type.appArg!
      let mut i := 0
      while v.isAppOf ``Nat.succ do
        i := i+1
        v ← Meta.whnf v.appArg!
      if let some n := v.rawNatLit? then
        let n := n+i
        if n > 256 then throwError "unexpected case count {n}"
        let mut hyp := mkIdent decl.userName
        let mut rest ← getMainGoal
        let mut gs := #[]
        for step in [:n] do
          let k := Syntax.mkNumLit (toString (n-1-step))
          let d := mkIdent (← mkFreshUserName `smaller)
          setGoals [rest]
          evalTactic (← `(tactic| rcases casesBelow $k $x $hyp with rfl | $d:ident))
          hyp := d
          let [one,two] ← getGoals | throwError "failed to split bound"
          setGoals [one]
          evalTactic (← `(tactic| (subst $x:ident; try simp only [Fin.val_mk])))
          gs := gs ++ (← getGoals).toArray
          rest := two
        setGoals [rest]
        evalTactic (← `(tactic| omega))
        setGoals gs.reverse.toList
        return
  throwError "missing strict natural number bound"

end Crypto.Bounded
