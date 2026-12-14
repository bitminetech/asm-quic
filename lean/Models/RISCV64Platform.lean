import Lean
import LeanRV64D.InstsEnd
import LeanRV64D.Fetch
import LeanRV64D.VmemUtils

/- A local ordinary-RAM interpretation of the four abstract platform
   operations reached by the selected integer handlers. Imported declarations
   remain intact. The adapter permits no I/O or load-reservation effects. -/
namespace Quic.RVPlatform
open Sail.ConcurrencyInterfaceV1 LeanRV64D

def sys_enable_experimental_extensions (_ : Unit) : Bool := false
def plat_term_write {α : Sort u} (_ : α) : SailM Unit := throw Sail.Error.Exit
def load_reservation [Arch] (_ : Arch.pa) (_ : Nat) : SailM Unit := throw Sail.Error.Exit
def match_reservation [Arch] (_ : Arch.pa) : Bool := false

open Lean
private def hooks : List Name :=
  [`sys_enable_experimental_extensions, `plat_term_write, `load_reservation, `match_reservation]

private def adapted (n : Name) : Name :=
  `Quic.RVPlatform ++ n.replacePrefix `LeanRV64D.Functions .anonymous

private def renameRefs (names : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (names.find? n).map fun m => mkConst m us
    | _ => none

private partial def specialize (n : Name) :
    StateT (NameSet × NameMap Name) CoreM Unit := do
  if (← get).1.contains n then return
  modify fun s => (s.1.insert n, s.2)
  if !(`LeanRV64D.Functions).isPrefixOf n then return
  let ci ← getConstInfo n
  let some body := ci.value? (allowOpaque := true) | return
  for dep in ci.type.getUsedConstants ++ body.getUsedConstants do
    specialize dep
  let names := (← get).2
  let ty := renameRefs names ci.type
  let val := renameRefs names body
  if ty == ci.type && val == body then return
  let target := adapted n
  match ci with
  | .defnInfo d =>
    addDecl (.defnDecl { d with name := target, type := ty, value := val, all := [target] })
  | .thmInfo d =>
    addDecl (.thmDecl { d with name := target, type := ty, value := val, all := [target] })
  | _ => throwError "unsupported platform dependency {n}"
  modify fun s => (s.1, s.2.insert n target)

set_option maxHeartbeats 0 in
run_cmd do
  let mut map : NameMap Name := {}
  for h in hooks do
    let name := `Quic.RVPlatform ++ h
    let .axiomInfo old ← getConstInfo h | throwError "hook changed {h}"
    let .defnInfo d ← getConstInfo name | throwError "missing platform definition {name}"
    unless old.type == d.instantiateTypeLevelParams (old.levelParams.map mkLevelParam) do
      throwError "platform hook signature changed {h}"
    map := map.insert h name
  let roots := [`fetch, `encdec_backwards, `encdec_compressed_backwards, `execute_LOAD,
                `execute_STORE, `execute_JAL, `execute_JALR, `execute_BTYPE, `currentlyEnabled.eq_def,
                `get_xLPE, `mem_write_value, `transform_effective_address, `translateAddr]
  let mut selected := roots.map fun n => `LeanRV64D.Functions ++ n
  for n in [`hartSupports, `get_xLPE, `currentlyEnabled] do
    let some eqns ← Elab.Command.liftTermElabM <| Meta.getEqnsFor? (`LeanRV64D.Functions ++ n)
      | throwError "missing equations for {n}"
    selected := selected ++ eqns.toList
  let (_,(_,names)) ← Elab.Command.liftCoreM <| (selected.forM specialize).run ({},map)
  let mut back : NameMap Name := {}
  for (orig, localName) in names do
    back := back.insert localName orig
  for (orig, localName) in names do
    if hooks.contains orig then continue
    let old ← getConstInfo orig
    let new ← getConstInfo localName
    unless renameRefs back new.type == old.type &&
        (new.value? (allowOpaque := true)).map (renameRefs back) == old.value? (allowOpaque := true) do
      throwError "platform specialization differs from the imported declaration {orig}"

end Quic.RVPlatform

-- The three well-founded definitions use the pinned equation lemmas for simplification.
attribute [irreducible] Quic.RVPlatform.hartSupports Quic.RVPlatform.currentlyEnabled
  Quic.RVPlatform.get_xLPE

-- Inside QUIC modules these names select the Linux ordinary-memory profile.
-- Fully qualified LeanRV64D.Functions names keep their original meanings.
namespace Quic
export RVPlatform (
  currentlyEnabled hartSupports get_xLPE fetch fetch_bytes encdec_backwards
  encdec_compressed_backwards execute_LOAD execute_STORE execute_JAL execute_JALR
  execute_BTYPE vmem_read vmem_write vmem_read_addr vmem_write_addr
  transform_effective_address get_transformed_data_addr translate_and_read_value
  translateAddr translate mem_write_value jump_to update_elp_state)
end Quic
