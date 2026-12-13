import Proofs.QuicCrxCompactRISCV64Header

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000

theorem excessiveCountExpected {l : Load .linuxRV} {s : Guest}
    (over : 4 < (countWord l s).toNat) :
    result machine l s = (2, liveByte s s.machine) := by
  let k := key l s
  let raw := Quic.CrxCompact.decode (liveByte s s.machine) k.space k.block
  have count : raw.ranges.length = 5 := by
    simp only [raw, Quic.CrxCompact.decode, List.length_map, List.length_range]
    exact Nat.min_eq_left (by change 5 ≤ (countWord l s).toNat; omega)
  have invalid : Quic.Reference.CrxCompact.valid raw = false := by
    simp [Quic.Reference.CrxCompact.valid, count]
  have status : Quic.Reference.CrxCompact.status raw = 2 := by
    simp [Quic.Reference.CrxCompact.status, invalid]
  change expected (liveByte s s.machine) k.space k.block = _
  unfold expected
  dsimp only
  rw [invalidRollback raw (by rw [status]; decide), status]
  rfl

theorem fetchFits (entry : Entered machine l s) (i : Nat) (hi : i ∈ offsets) :
    FitsLive (codeLoan machine.image (key l s)) ⟨.fetch, offset l.actualEntry i, 4⟩ := by
  let code := codeLoan machine.image (key l s)
  have valid := entry.2.1.readValid code (by change code ∈ reads .linuxRV machine.image (key l s); simp [code, reads])
  exact offsetFits code valid i 4 (by change i+4 ≤ 316; exact (offsetBound i hi).1) (by decide) .fetch

theorem idleSafe (entry : Entered machine l s) (i : Nat) (hi : i ∈ offsets) :
    Safe .linuxRV machine.image (machine.byte s) (key l s) (plain l.actualEntry i) :=
  ⟨rfl, fetchFits entry i hi, by simp [plain]⟩

theorem countTraceSafe (entry : Entered machine l s) (o : Observation) (mem : o ∈ countTrace l s) :
    Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  simp [countTrace] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, fetchFits entry 0 (by decide +kernel), ?_⟩
    intro e eh
    simp only [readAt, List.mem_singleton] at eh
    subst e
    exact .inl (headerCountFits entry.2.1)
  · exact idleSafe entry 4 (by decide +kernel)
  · exact idleSafe entry 8 (by decide +kernel)
  · exact idleSafe entry 300 (by decide +kernel)
  · exact idleSafe entry 304 (by decide +kernel)

theorem excessiveCountAll (entry : Entered machine l s) (over : 4 < (countWord l s).toNat)
    (run : Chain (machine.step l) s trace t) :
    (∀ o ∈ trace, Safe .linuxRV machine.image (machine.byte s) (key l s) o) ∧
    trace.length ≤ 5 ∧
    (machine.complete l t → trace = countTrace l s ∧
      (machine.status t, machine.byte t) = result machine l s ∧ machine.abi l s t) := by
  obtain ⟨finished, execution, complete, abi, value, memory⟩ := countReject entry over
  have start : withMachine s s.machine = s := by cases s; rfl
  rw [show s = withMachine s s.machine from start.symm] at run
  have halt := stopped complete
  obtain ⟨tail, whole, _⟩ := chainPrefix (step := step (resume l)) (deterministic (resume l)) run execution halt
  refine ⟨fun o mem => countTraceSafe entry o ?_, ?_, ?_⟩
  · rw [whole]
    exact List.mem_append_left _ mem
  · have eq := congrArg List.length whole
    simp [countTrace] at eq
    omega
  · intro terminal
    obtain ⟨traceEq, stateEq⟩ :=
      completedUnique (step := step (resume l)) (deterministic (resume l)) run execution (stopped terminal) halt
    subst t
    refine ⟨traceEq, ?_, abi⟩
    rw [excessiveCountExpected over]
    exact Prod.ext value (by funext a; simp [machine, withMachine, liveByte, memory])

end Quic.CrxCompact.RISCV64
