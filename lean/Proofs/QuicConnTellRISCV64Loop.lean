import Proofs.QuicConnTellRISCV64WalkSeen

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


variable {z : VisitLinks .linuxRV} {prior : List Nat} {xs : List Stream}
    {m : Bytes} {slots : List (Nat × Address)} {tx : Nat → List Nat} {q : Request} {c : Cursor}

theorem walkLoop (e : Loaded l a) (lookup : LookupImage a) (image : VisitImage a z)
    (fresh : VisitSpace .linuxRV slots) {n : Nat} (size : prior.length ≤ n)
    (act : Active l a s 256) (ptr : HasWord s 18 (successor xs))
    (src : Walking a.b m q c prior xs tx) (bank : Installed .linuxRV a.b m (bytes a s) slots) :
    ∃ log t dst, Route engine .linuxRV a.b (walkChildren a z) log s t ∧ Active l a t 312 ∧
      Installed .linuxRV a.b dst (bytes a t) slots ∧
      WalkSeen a z tx q.mask c prior (xs.map Stream.mask) (StreamFree.shape src.heap) log ∧
      cost walkWeight log ≤ walkBudget tx n xs ∧ WalkResult .linuxRV a.b a.calls z m dst q c prior xs tx := by
  induction xs generalizing n s m c prior with
  | nil =>
    have stop : successor [] = -1 := by decide
    rw [stop] at ptr
    obtain ⟨t,test,at',_,mem⟩ := indexStep e act ptr
    rw [if_pos rfl] at at'
    refine ⟨_,t,m,.block test (indexScope e),at',?_,?_,?_,src.stop⟩
    · rw [mem];exact bank
    · rw [List.map_nil,WalkSeen] <;> rfl
    · erw [costSteps];exact Nat.le_refl 2
  | cons x xs ih =>
    obtain ⟨look,log,u,ran,au,pu,bu,checked,seen,bound,⟨step⟩⟩ :=
      runRound e lookup image act ptr src bank fresh
    obtain ⟨tail,t,dst,rest,at',bt,view,costTail,result⟩ :=
      ih (n := n+1) (s := u) (m := bytes a u) (c := advance (outcome q c x))
        (prior := survived prior x (outcome q c x)) (survivedBound size) au pu step.next bu
    rw [step.shape] at view
    refine ⟨_,t,dst,ran.append rest,at',bt,WalkSeen.more checked seen view,?_,step.join e.geometry result⟩
    rw [walkBudget]
    exact boundAppend (Nat.le_trans bound (Nat.add_le_add_left (budgetBound size) 30)) costTail

theorem runWalk (e : Loaded l a) (lookup : LookupImage a) (image : VisitImage a z)
    (act : Active l a s 248) (src : Walking a.b m q c [] xs tx)
    (bank : Installed .linuxRV a.b m (bytes a s) slots) (fresh : VisitSpace .linuxRV slots) :
    ∃ log t dst, Route engine .linuxRV a.b (walkChildren a z)
      ((rootLog a.b).map Observation.step ++ log) s t ∧ Active l a t 312 ∧
      Installed .linuxRV a.b dst (bytes a t) slots ∧
      WalkSeen a z tx q.mask c [] (xs.map Stream.mask) (StreamFree.shape src.heap) log ∧
      cost walkWeight log ≤ walkBudget tx 0 xs ∧ WalkResult .linuxRV a.b a.calls z m dst q c [] xs tx := by
  obtain ⟨v,first,av,pv,eq⟩ := rootStep e act (src.first e.geometry bank)
  rw [← eq] at bank
  obtain ⟨log,t,dst,run,post⟩ := walkLoop e lookup image fresh (Nat.le_refl 0) av pv src bank
  exact ⟨log,t,dst,(Route.block (c := walkChildren a z) first (rootScope e)).append run,post⟩

end Quic.ConnTell.RISCV64
