import Models.AsmCrypto.X86Execution
import Models.AsmCrypto.X86SHA256Decode
import Proofs.AsmCrypto.ARM64.ImportedAccess

namespace Crypto.X86_64
open X86
open Crypto.ARM64.Imported (DataAccess)

theorem scalar_accesses_defined (i : Instr) (s : Cpu) (leaf : ScalarLeaf i) :
    ∃ accesses, dataAccesses i s = some accesses := by
  rcases i with ⟨op,len⟩
  obtain ⟨form,h⟩ := leaf
  change op = form.op at h
  subst op
  cases form <;> exact ⟨_, rfl⟩

def observeCode : List Instr → Cpu → List Event
  | [], _ => []
  | i::rest, s => (s.rip,i,(dataAccesses i s).getD []) :: observeCode rest (X86.step i s)

theorem ObservedExecution.append {base a b c x y}
    (left : ObservedExecution base a x b) (right : ObservedExecution base b y c) :
    ObservedExecution base a (x++y) c := by
  induction left with
  | nil => exact right
  | cons fetch steps obs rest ih => exact .cons fetch steps obs (ih right)

/-- The encoded address expression of a data operand. Implicit stack
operands use RSP as their base and a displacement of -8 for PUSH. -/
structure AccessForm where
  write : Bool
  ea : Ea
  bytes : Nat

def form (write : Bool) (size : Size) : Operand → List AccessForm
  | .mem ea => [⟨write, ea, size.bytes⟩]
  | _ => []

def accessForms (i : Instr) : Option (List AccessForm) :=
  match i.op with
  | .mov sz dst src => some (form false sz src ++ form true sz dst)
  | .movx _ _ sz _ src => some (form false sz src)
  | .bin k sz dst src =>
    let writes := match k with | .cmp | .test => [] | _ => form true sz dst
    some (form false sz dst ++ form false sz src ++ writes)
  | .rot _ sz dst _ | .shift _ sz dst _ | .un _ sz dst =>
    some (form false sz dst ++ form true sz dst)
  | .push .q (.reg ..) => some [⟨true, {base := some .rsp, disp := -8}, 8⟩]
  | .pop .q (.reg ..) | .ret => some [⟨false, {base := some .rsp}, 8⟩]
  | .lea .. | .bswap .. | .jmp (.rel _) | .jcc .. => some []
  | _ => none

def AccessForm.eval (s : Cpu) (nr : Val) (a : AccessForm) : DataAccess :=
  ⟨a.write, a.ea.addr s nr, a.bytes⟩

theorem dataAccesses_forms (i : Instr) (s : Cpu) (supported : ScalarLeaf i) :
    dataAccesses i s = (accessForms i).map (List.map (AccessForm.eval s (s.rip + BitVec.ofNat 64 i.len))) := by
  obtain ⟨op,len⟩ := i
  obtain ⟨sample,eq⟩ := supported
  change op = sample.op at eq
  subst op
  have evaluate (nr : Val) (write : Bool) (sz : Size) (o : Operand) :
      (form write sz o).map (AccessForm.eval s nr) = operandAccess s nr write sz o := by
    cases o <;> rfl
  cases sample
  all_goals try cases ‹BinKind›
  all_goals try cases ‹Bool›
  all_goals simp [ScalarForm.op, dataAccesses, accessForms, List.map_append, evaluate,
    AccessForm.eval, Ea.addr, Ea.offset, BitVec.sub_eq_add_neg]

def directStack (a : AccessForm) : Prop :=
  a.ea.base = some .rsp ∧ a.ea.index = none ∧ a.ea.ripRel = false ∧ a.ea.seg = none

private instance (a : AccessForm) : Decidable (directStack a) := by
  unfold directStack
  infer_instance

end Crypto.X86_64
