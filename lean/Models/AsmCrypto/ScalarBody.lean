import Models.RISCV64Platform
import Lean.Elab.Term
import LeanRV64D.InstsEnd

open Lean Meta Elab Term

namespace Crypto.RISCV64

/-- Specialize only the outer Sail dispatcher, with a definitional equality
    check against the pinned function before returning the reduced term. -/
elab "scalarBody% " t:term : term => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let body ← unfoldDefinition e
  let out ← withReducible (whnf body)
  if out.getUsedConstants.contains ``LeanRV64D.Functions.execute then
    throwError "Sail dispatch specialization was incomplete"
  let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) e out
    | throwError "dispatcher reduction failed kernel equality"
  let .const name us := out.getAppFn | throwError "expected a direct Sail handler"
  let target := name.replacePrefix `LeanRV64D.Functions `Quic.RVPlatform
  if (← getEnv).contains target then
    return mkAppN (mkConst target us) out.getAppArgs
  return out

end Crypto.RISCV64
