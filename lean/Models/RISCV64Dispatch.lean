import Models.RISCV64Platform

/- Reduce the pinned dispatcher at one concrete decoded instruction before
   applying the ordinary-RAM interpretation. The full dispatcher also names
   unrelated floating-point, entropy and device hooks. -/
namespace Quic.RVPlatform
open Lean Lean.Meta Lean.Elab.Term

private def platformHandler (n : Name) : Name :=
  match n with
  | `LeanRV64D.Functions.execute_LOAD => `Quic.RVPlatform.execute_LOAD
  | `LeanRV64D.Functions.execute_STORE => `Quic.RVPlatform.execute_STORE
  | `LeanRV64D.Functions.execute_BTYPE => `Quic.RVPlatform.execute_BTYPE
  | `LeanRV64D.Functions.execute_JAL => `Quic.RVPlatform.execute_JAL
  | `LeanRV64D.Functions.execute_JALR => `Quic.RVPlatform.execute_JALR
  | _ => n

elab "rvDispatch[" instr:term "]" : term => do
  let i ← instantiateMVars (← elabTermEnsuringType instr (mkConst ``LeanRV64D.instruction))
  if i.hasFVar || i.hasMVar then throwError "expected a closed instruction"
  let concrete ← withTransparency .all (whnf i)
  let original := mkApp (mkConst ``LeanRV64D.Functions.execute) i
  let body ← unfoldDefinition (mkApp (mkConst ``LeanRV64D.Functions.execute) concrete)
  let selected ← withReducible (whnf body)
  let .const handler us := selected.getAppFn | throwError "expected a direct Sail handler"
  let allowed := [`execute_LOAD, `execute_STORE, `execute_BTYPE, `execute_JALR,
                  `execute_JAL, `execute_ADDIW, `execute_ITYPE, `execute_RTYPE, `execute_SHIFTIOP, `execute_MUL]
  unless allowed.any (fun n => handler == `LeanRV64D.Functions ++ n) do
    throwError "unexpected Sail handler {handler}"
  let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) original selected
    | throwError "selected handler differs from the pinned Sail dispatcher"
  return mkAppN (mkConst (platformHandler handler) us) selected.getAppArgs

end Quic.RVPlatform
