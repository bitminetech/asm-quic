import Proofs.QuicCrxCompactRISCV64Execution

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000


open Classical in
def completeTrace (l : Load .linuxRV) (s : Guest) :=
  if 4 < (countWord l s).toNat then countTrace l s
  else if (countWord l s).toNat = 0 then emptyTrace l s
  else if willMove l s then
    updatedTrace l s ((checkedEnd l s).getD 0) ((countWord l s).toNat-1)
  else unchangedTrace l s

theorem canonical (entry : Entered machine l s) :
    Terminal l s (completeTrace l s) ∧
    (completeTrace l s).length ≤ 128 + 7 * moved (machine.byte s) (key l s) ∧
    ∀ o ∈ completeTrace l s, Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  unfold completeTrace
  split
  next over =>
    obtain ⟨t,run,done,abi,code,mem⟩ := countReject entry over
    have start : withMachine s s.machine = s := by cases s; rfl
    unfold Executes at run
    rw [start] at run
    refine ⟨⟨withMachine s t,run,done,?_,abi⟩,?_,countTraceSafe entry⟩
    · rw [excessiveCountExpected over]
      exact Prod.ext code (by funext a; simp [machine,withMachine,liveByte,mem])
    · change 5 ≤ 128 + _
      omega
  next ok =>
    have small := Nat.le_of_not_gt ok
    split
    next zero =>
      have empty : countWord l s = 0 := BitVec.eq_of_toNat_eq zero
      exact ⟨emptyExecution entry empty, Nat.le_trans (emptyBound l s) (by omega), emptySafe entry⟩
    next nz =>
      have pos := Nat.pos_of_ne_zero nz
      split
      next update =>
        cases hit : checkedEnd l s with
        | none =>
          have good := update.1
          have bad := rejectedResult small pos hit
          have code := congrArg Prod.fst bad
          change (expected (liveByte s s.machine) (key l s).space (key l s).block).1 = 2 at code
          rw [Format.expectedStatus] at code
          change BitVec.ofNat 64 (Quic.Reference.CrxCompact.status (inputState l s)) = 2 at code
          rw [good] at code
          contradiction
        | some last =>
          have ctx : Changes l s last := ⟨small,pos,hit,update⟩
          have size : (countWord l s).toNat = (countWord l s).toNat-1+1 := by omega
          exact ⟨updatedExecution entry ctx size,updatedBound ctx size,updatedSafe entry ctx size⟩
      next skip =>
        obtain ⟨exec,bound,safe⟩ := unchangedRun entry small pos skip
        exact ⟨exec,Nat.le_trans bound (by omega),safe⟩

theorem allPaths (entry : Entered machine l s) (run : Chain (machine.step l) s trace t) :
    (∀ o ∈ trace, Safe .linuxRV machine.image (machine.byte s) (key l s) o) ∧
    trace.length ≤ 128 + 7 * moved (machine.byte s) (key l s) ∧
    (machine.complete l t → trace = completeTrace l s ∧
      (machine.status t, machine.byte t) = result machine l s ∧ machine.abi l s t) := by
  obtain ⟨⟨out,execution,done,resultEq,abi⟩,bound,safe⟩ := canonical entry
  have halt := stopped done
  obtain ⟨tail, whole, _⟩ := chainPrefix (step := step (resume l)) (deterministic (resume l)) run execution halt
  refine ⟨fun o mem => safe o ?_, ?_, ?_⟩
  · rw [whole]
    exact List.mem_append_left _ mem
  · rw [whole, List.length_append] at bound
    omega
  · intro terminal
    obtain ⟨traceEq, stateEq⟩ :=
      completedUnique (step := step (resume l)) (deterministic (resume l)) run execution (stopped terminal) halt
    subst t
    exact ⟨traceEq, resultEq, abi⟩

end Quic.CrxCompact.RISCV64
