import Proofs.QuicCrxCompactRISCV64BoundsResult

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

open Quic.Reference.CrxCompact

def emptyRoute (l : Load .linuxRV) (s : Guest) :=
  boundsRoute (baseWord l s) 0 (takenWord l s)

def emptyTrace (l : Load .linuxRV) (s : Guest) : List Observation :=
  startTrace l s ++ ((emptyRoute l s).1.map (plain l.actualEntry) ++ exitTrace l (emptyRoute l s).2)

theorem emptyPC (l : Load .linuxRV) (s : Guest) :
    (emptyRoute l s).2 = if (takenWord l s).toNat ≠ 0 ∨ maxCryptoOffset < (baseWord l s).toNat
      then 300 else 308 := by
  rw [emptyRoute, boundsDestination]
  by_cases zero : takenWord l s = 0
  · simp [zero,capacity]
  have nz : (takenWord l s).toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
  simp [nz,Nat.pos_of_ne_zero nz]

theorem emptyExit (l : Load .linuxRV) (s : Guest) :
    (emptyRoute l s).2 = 300 ∨ (emptyRoute l s).2 = 292 ∨ (emptyRoute l s).2 = 308 := by
  rw [emptyPC]
  split <;> simp

theorem emptyExpected {l : Load .linuxRV} {s : Guest} (zero : countWord l s = 0) :
    result machine l s = (exitCode (emptyRoute l s).2, liveByte s s.machine) := by
  let k := key l s
  let raw := Quic.CrxCompact.decode (liveByte s s.machine) k.space k.block
  have empty : raw.ranges = [] := by
    change word (liveByte s s.machine) (offset k.space countOffset) = 0 at zero
    simp [raw, Quic.CrxCompact.decode, zero]
  have validIff : valid raw = true ↔
      (takenWord l s).toNat = 0 ∧ (baseWord l s).toNat ≤ maxCryptoOffset := by
    simp [valid, empty, separated, contiguousPrefix, endOf]
    rfl
  change expected (liveByte s s.machine) k.space k.block = _
  unfold expected
  dsimp only
  rw [emptyPC]
  by_cases ok : valid raw = true
  · have both := validIff.mp ok
    have consumed : raw.taken = 0 := both.1
    have code : status raw = 0 := by simp [status, ok, empty, endOf, capacity]
    rw [untakenRollback raw consumed, code]
    change (Quic.CrxCompact.decode (liveByte s s.machine) k.space k.block).taken = 0 at consumed
    simp [consumed, both.1, Nat.not_lt.mpr both.2, exitCode]
  · have bad : (takenWord l s).toNat ≠ 0 ∨ maxCryptoOffset < (baseWord l s).toNat := by
      rw [validIff] at ok
      omega
    have code : status raw = 2 := by simp [status, Bool.eq_false_iff.mpr ok]
    rw [invalidRollback raw (by rw [code]; decide), code]
    simp [bad,exitCode]

theorem emptyExecution (entry : Entered machine l s) (zero : countWord l s = 0) :
    ∃ t, Chain (machine.step l) s (emptyTrace l s) t ∧ machine.complete l t ∧
      (machine.status t, machine.byte t) = result machine l s ∧ machine.abi l s t := by
  have beginRun := loadHeader entry (by rw [zero]; decide)
  rw [if_pos zero] at beginRun
  obtain ⟨c, start, headerReady, high⟩ := beginRun
  obtain ⟨d, bounds, last⟩ := checkBounds entry c (last := 0) ⟨headerReady, high⟩
  obtain ⟨t, finish, done, abi, statusEq, memory⟩ := runExit entry _ d (emptyExit l s)
  have original : t.mem = s.machine.mem := memory.trans last.unchanged
  have run : Executes l s (emptyTrace l s) s.machine t :=
    chainAppend start (chainAppend bounds finish)
  have initial : withMachine s s.machine = s := by cases s; rfl
  refine ⟨withMachine s t, ?_, done, ?_, abi⟩
  · unfold Executes at run
    rw [initial] at run
    exact run
  · rw [emptyExpected zero]
    exact Prod.ext statusEq (by funext a; simp [machine, withMachine, liveByte, original])

theorem emptySafe (entry : Entered machine l s) :
    ∀ o ∈ emptyTrace l s, Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  intro o ho
  simp only [emptyTrace, List.mem_append] at ho
  rcases ho with h | h | h
  · exact startSafe entry _ h
  · exact boundsSafe entry (baseWord l s) 0 (takenWord l s) _ h
  · exact exitSafe entry _ (emptyExit l s) _ h

theorem emptyBound (l : Load .linuxRV) (s : Guest) :
    (emptyTrace l s).length ≤ 18 := by
  have middle := (boundsSites (baseWord l s) 0 (takenWord l s)).1
  simp only [emptyTrace, emptyRoute, List.length_append, List.length_map]
  change 7 + (_ + 2) ≤ 18
  omega

theorem emptyAll (entry : Entered machine l s) (zero : countWord l s = 0)
    (run : Chain (machine.step l) s trace t) :
    (∀ o ∈ trace, Safe .linuxRV machine.image (machine.byte s) (key l s) o) ∧
    trace.length ≤ 18 ∧
    (machine.complete l t → trace = emptyTrace l s ∧
      (machine.status t, machine.byte t) = result machine l s ∧ machine.abi l s t) := by
  obtain ⟨out, execution, done, resultEq, abi⟩ := emptyExecution entry zero
  have halt := stopped done
  obtain ⟨tail, whole, _⟩ := chainPrefix (step := step (resume l)) (deterministic (resume l)) run execution halt
  refine ⟨fun o mem => emptySafe entry o ?_, ?_, ?_⟩
  · rw [whole]
    exact List.mem_append_left _ mem
  · have bound := emptyBound l s
    rw [whole, List.length_append] at bound
    omega
  · intro terminal
    obtain ⟨traceEq, stateEq⟩ :=
      completedUnique (step := step (resume l)) (deterministic (resume l)) run execution (stopped terminal) halt
    subst t
    exact ⟨traceEq, resultEq, abi⟩

end Quic.CrxCompact.RISCV64
