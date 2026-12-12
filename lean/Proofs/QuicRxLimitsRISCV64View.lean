import Proofs.QuicRxLimitsRISCV64Scalar

set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.RxLimits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

/-- Register values and the ordered stores carried by the path proof.
`Represents` relates this view to the actual Sail machine after each step. -/
structure View where
  pc : Address
  registers : Gpr → Option Word
  writes : List (Address × Word)

def applyWrites (t : RAMMachine) (writes : List (Address × Word)) : RAMMachine :=
  writes.foldl (fun m av => patchWord m av.1 av.2) t

theorem applyWrites_append (t : RAMMachine) (writes : List (Address × Word)) (a v : Address) :
    applyWrites t (writes ++ [(a, v)]) = patchWord (applyWrites t writes) a v := by
  simp [applyWrites, List.foldl_append]

structure Represents (base : RAMMachine) (view : View) (t : RAMMachine) : Prop where
  atPC : t.regs.get? .PC = some view.pc
  registers : ∀ r, r.get t = view.registers r
  memory : t.mem = (applyWrites base view.writes).mem

def initialView (l : Load .linuxRV) (s : Guest) : View :=
  ⟨l.actualEntry, fun r => r.get s.machine, []⟩

theorem initial_represents {l s} (h : Loaded l s) :
    Represents s.machine (initialView l s) s.machine := ⟨h.atPC, fun _ => rfl, rfl⟩

def View.value (v : View) (q : Gpr) : Word := (v.registers q).getD 0

def View.source (v : View) : Option Gpr → Option Word
  | none => some 0
  | some q => v.registers q

def View.ready (v : View) (q : Gpr) : Prop :=
  v.registers q = some (v.value q)

def View.sourceReady (v : View) (q : Option Gpr) : Prop :=
  v.source q = some ((v.source q).getD 0)

def View.update (v : View) (q : Gpr) (w : Word) (pc : Address) : View :=
  {v with pc := pc, registers := fun r => if r = q then some w else v.registers r}

def viewGrant (a : Action) (s : Guest) (v : View) : Prop :=
  match a with
  | .load _ base off loc => v.ready base ∧
      v.value base + sign_extend (m := 64) off = loc.pointer s.buffers
  | .store src base off loc => v.ready src ∧ v.ready base ∧
      v.value base + sign_extend (m := 64) off = loc.pointer s.buffers
  | .addImm _ src _ => v.sourceReady src
  | .shift _ src _ => v.ready src
  | .arith _ lhs rhs _ => v.ready lhs ∧ v.ready rhs
  | .branch _ lhs rhs _ _ => v.sourceReady lhs ∧ v.sourceReady rhs
  | .jump _ _ | .ret => True

def viewEffect (a : Action) (l : Load .linuxRV) (s : Guest) (v : View) (next : Address) : View :=
  match a with
  | .load dst _ _ loc => v.update dst (mappedBytes s.mapping (loc.pointer s.buffers) 8) next
  | .store src _ _ loc => {v with pc := next, writes := v.writes ++ [(s.physicalAt (loc.pointer s.buffers), v.value src)]}
  | .addImm dst src imm => v.update dst ((v.source src).getD 0 + sign_extend (m := 64) imm) next
  | .shift dst src imm => v.update dst (logicalShift (v.value src) imm) next
  | .arith dst lhs rhs op => v.update dst (op.apply (v.value lhs) (v.value rhs)) next
  | .branch kind lhs rhs _ target => {v with pc :=
      (if condition kind ((v.source lhs).getD 0) ((v.source rhs).getD 0) then address l.actualEntry target else next)}
  | .jump _ target => {v with pc := address l.actualEntry target}
  | .ret => {v with pc := returnPC l}

def viewAt (l : Load .linuxRV) (s : Guest) (v : View) (i : Nat) : View :=
  (viewEffect (row i).2 l s v (address l.actualEntry (i + (row i).1)))

def alongView (l : Load .linuxRV) (s : Guest) (v : View) (rows : List Nat) : View :=
  rows.foldl (viewAt l s) v

def ViewPlan (l : Load .linuxRV) (s : Guest) : List Nat → View → Prop
  | [], _ => True
  | i :: is, v => v.pc = address l.actualEntry i ∧
    viewGrant (row i).2 s v ∧ ViewPlan l s is (viewAt l s v i)

private theorem source_agree {t base v} (h : Represents base v t) (q : Option Gpr) :
    getSource t q = v.source q := by
  cases q with
  | none => rfl
  | some q => exact h.registers q

private theorem grant_agree {t base v} (h : Represents base v t) (a : Action) (s : Guest) :
    a.grant s t = viewGrant a s v := by
  cases a <;> simp [Action.grant, viewGrant, RegReady, Ready, regValue, readValue,
    View.ready, View.sourceReady, View.value, h.registers, source_agree h]

private theorem update_represents {t base v} (h : Represents base v t) (q : Gpr) (w : Word) (pc : Address) :
    Represents base (v.update q w pc) (update t q w pc) := by
  refine ⟨pcUpdate _ _ _ _, ?_, (memUpdate _ _ _ _).trans h.memory⟩
  intro r
  rw [getUpdate, h.registers]
  rfl

private theorem set_represents {t base v} (h : Represents base v t) (pc : Address) :
    Represents base {v with pc := pc} (setPCs t pc) := by
  refine ⟨pcSet _ _, ?_, (memSet _ _).trans h.memory⟩
  intro r
  exact (getSet r _ _).trans (h.registers r)

private theorem effect_represents {t base v} (h : Represents base v t)
    (a : Action) (l : Load .linuxRV) (s : Guest) (next : Address) :
    Represents base (viewEffect a l s v next) (a.effect l s t next) := by
  cases a with
  | load => exact update_represents h _ _ _
  | store src q off loc =>
    simp only [viewEffect, Action.effect, regValue, h.registers]
    refine ⟨read_put _ _ _, ?_, ?_⟩
    · intro r
      rw [Gpr.get_pc, gprPatch, Gpr.get_next, h.registers]
    · rw [memPut, patchPutMem, applyWrites_append]
      exact memPatch _ _ h.memory _ _
  | addImm =>
    simp only [viewEffect, Action.effect, readValue, source_agree h]
    exact update_represents h _ _ _
  | shift =>
    simp only [viewEffect, Action.effect, regValue, h.registers]
    exact update_represents h _ _ _
  | arith =>
    simp only [viewEffect, Action.effect, regValue, h.registers]
    exact update_represents h _ _ _
  | branch =>
    simp only [viewEffect, Action.effect, readValue, source_agree h]
    exact set_represents h _
  | jump => exact set_represents h _
  | ret => exact set_represents h _

theorem plan_from_view {l s v t} (rows : List Nat) (defined : ViewPlan l s rows v)
    (agree : Represents s.machine v t) :
    Plan l s rows t (along l s t rows) ∧
      Represents s.machine (alongView l s v rows) (along l s t rows) := by
  induction rows generalizing v t with
  | nil => exact ⟨rfl, agree⟩
  | cons i rows ih =>
    obtain ⟨pc, granted, remaining⟩ := defined
    have step := effect_represents agree (row i).2 l s (address l.actualEntry (i + (row i).1))
    obtain ⟨tail, last⟩ := ih remaining step
    exact ⟨⟨agree.atPC.trans (congrArg some pc), (grant_agree agree _ _).symm ▸ granted, tail⟩, last⟩

end Quic.RxLimits.RISCV64
