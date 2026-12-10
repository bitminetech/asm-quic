import Lean.Meta.Basic
import Lean.Meta.ExprDefEq
import Lean.Util.CollectAxioms

open Lean Meta

/-- This checker validates only a named scoped statement; it does not register
or establish an `equal` claim. The runner must independently pin and isolate
all imported expected definitions and their semantic dependencies. -/
private def check (proofModule expectedModule theoremName expectedName : Name) : MetaM Unit := do
  let env ← getEnv
  let some proofOrigin := env.getModuleIdxFor? theoremName
    | throwError "missing theorem {theoremName}"
  let some expectedOrigin := env.getModuleIdxFor? expectedName
    | throwError "missing expected statement {expectedName}"
  unless env.getModuleIdx? proofModule == some proofOrigin &&
      env.getModuleIdx? expectedModule == some expectedOrigin do
    throwError "unexpected declaration provider"
  let .thmInfo declaration ← getConstInfo theoremName
    | throwError "{theoremName} must be a theorem"
  let .defnInfo expected ← getConstInfo expectedName
    | throwError "{expectedName} must be a definition"
  unless declaration.levelParams.isEmpty && expected.levelParams.isEmpty do
    throwError "the registered statement must be closed and target-specific"
  unless ← withTransparency .all <| isDefEq declaration.type (mkConst expectedName) do
    throwError "the theorem type differs from the pinned statement"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let (_, closure) := ((CollectAxioms.collect theoremName).run env).run {}
  let forbidden := closure.axioms.filter fun name => !allowed.contains name
  unless forbidden.isEmpty do
    throwError "forbidden axioms: {forbidden}"
  IO.println s!"PASS scoped statement {theoremName}, axioms {closure.axioms}"
  for dependency in env.header.moduleNames do
    IO.println s!"DEPENDENCY {dependency}"

def main (args : List String) : IO Unit := do
  let [proofModule, expectedModule, theoremName, expectedName] := args.map String.toName
    | throw (IO.userError "usage: CheckScoped PROOF_MODULE EXPECTED_MODULE THEOREM EXPECTED")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := expectedModule}, {module := proofModule}] {} (loadExts := false)
  let _ ← (check proofModule expectedModule theoremName expectedName).toIO
    {fileName := "CheckScoped", fileMap := default} {env}
