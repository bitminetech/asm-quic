import Proofs.QuicCrxCompactX86Memory
import Proofs.QuicCrxCompactReference

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem excessiveCountExpected {os : OS} {l : Load os.profile} {s : State}
    (over : 4 < (s.cpu.mem.readSize .q (offset s.cpu.regs.rdi countOffset)).toNat) :
    result (machine os) l s = (2, s.cpu.mem.read) := by
  let raw := Quic.CrxCompact.decode s.cpu.mem.read s.cpu.regs.rdi s.cpu.regs.rsi
  have count : raw.ranges.length = 5 := by
    have limit := Nat.min_eq_left (show 5 ≤
      (s.cpu.mem.readSize .q (offset s.cpu.regs.rdi countOffset)).toNat by omega)
    simp only [raw, Quic.CrxCompact.decode, List.length_map, List.length_range, readWordLayout]
    exact limit
  have invalid : Quic.Reference.CrxCompact.valid raw = false := by
    simp [Quic.Reference.CrxCompact.valid, count]
  have status : Quic.Reference.CrxCompact.status raw = 2 := by
    simp [Quic.Reference.CrxCompact.status, invalid]
  change expected s.cpu.mem.read s.cpu.regs.rdi s.cpu.regs.rsi = _
  unfold expected
  dsimp only
  rw [invalidRollback raw (by rw [status]; decide), status]
  rfl

theorem countTraceSafe {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (o : Observation) (mem : o ∈ countTrace (key l s)) :
    Safe os.profile (machine os).image (machine os |>.byte s) (key l s) o := by
  let k := key l s
  let image := linkedImage os.profile
  have geom : Geometry os.profile image k := entry.2.1
  have code := geom.readValid (codeLoan image k) (by simp [reads])
  have stack := geom.readValid (stackLoan os.profile k) (by simp [reads])
  have size : (codeLoan image k).size = 333 := by cases os <;> rfl
  have stackSize : (stackLoan os.profile k).size = 8 := by cases os <;> rfl
  have codeFits (i w : Nat) (hi : i + w ≤ 333) (pos : 0 < w) :=
    offsetFits (codeLoan image k) code i w (size ▸ hi) pos .fetch
  have stackFits : FitsLive (stackLoan os.profile k) ⟨.read, k.stack, 8⟩ := by
    simpa [stackLoan] using offsetFits (stackLoan os.profile k) stack 0 8
      (by rw [stackSize]; decide) (by decide) .read
  simp [countTrace] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, codeFits 0 7 (by decide) (by decide), ?_⟩
    intro e eh
    simp only [readAt, List.mem_singleton] at eh
    subst e
    exact .inl (headerCountFits geom)
  · exact ⟨rfl, codeFits 7 4 (by decide) (by decide), by simp [idle]⟩
  · exact ⟨rfl, codeFits 11 6 (by decide) (by decide), by simp [idle]⟩
  · exact ⟨rfl, codeFits 324 5 (by decide) (by decide), by simp [idle]⟩
  · refine ⟨rfl, codeFits 329 1 (by decide) (by decide), ?_⟩
    intro e eh
    simp only [readAt, List.mem_singleton] at eh
    subst e
    exact .inr (.inr (.inr stackFits))

theorem excessiveCountAll {os : OS} {l : Load os.profile} {s t : State} {trace : List Observation}
    (entry : Entered (machine os) l s)
    (over : 4 < (s.cpu.mem.readSize .q (offset s.cpu.regs.rdi countOffset)).toNat)
    (run : Chain ((machine os).step l) s trace t) :
    (∀ o ∈ trace, Safe os.profile (machine os).image (machine os |>.byte s) (key l s) o) ∧
    trace.length ≤ 5 ∧
    ((machine os).complete l t →
      trace = countTrace (key l s) ∧
      ((machine os).status t, (machine os).byte t) = result (machine os) l s ∧
      (machine os).abi l s t) := by
  obtain ⟨finished, execution, complete, abi, value, memory⟩ := countReject entry over
  have halt := stopped (base := l.actualEntry) complete
  obtain ⟨tail, whole, _⟩ :=
    chainPrefix (step := (machine os).step l) (deterministic l.actualEntry (resume l)) run execution halt
  refine ⟨fun o mem => countTraceSafe entry o ?_, ?_, ?_⟩
  · rw [whole]
    exact List.mem_append_left _ mem
  · have eq := congrArg List.length whole
    simp [countTrace] at eq
    omega
  · intro terminal
    obtain ⟨traceEq, stateEq⟩ :=
      completedUnique (step := (machine os).step l) (deterministic l.actualEntry (resume l))
        run execution (stopped (base := l.actualEntry) terminal) halt
    subst t
    refine ⟨traceEq, ?_, abi⟩
    rw [excessiveCountExpected over]
    exact Prod.ext value (by change finished.cpu.mem.read = s.cpu.mem.read; rw [memory])

end Quic.CrxCompact.X86_64
