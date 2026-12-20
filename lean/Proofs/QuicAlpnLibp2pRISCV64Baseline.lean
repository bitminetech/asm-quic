import Proofs.QuicAlpnLibp2pRISCV64Header
import Proofs.QuicAlpnLibp2pRISCV64Scan
import Proofs.QuicAlpnLibp2pReference

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

noncomputable section
namespace Quic.AlpnLibp2p.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

private theorem wireOnBoundsFalse (p : Public) (lengthEq : p.bytes.length = p.extent)
    (h : ¬ (4 ≤ p.extent ∧ p.extent ≤ 65535)) : wireOffers p.bytes = false := by
  cases hs : p.bytes with
  | nil => rfl
  | cons hi tail =>
    cases tail with
    | nil => rfl
    | cons lo rest =>
      have hl : p.extent = rest.length + 2 := by simp [hs] at lengthEq; omega
      have fail : ¬ (rest.length ≤ 65533 ∧ 2 ≤ rest.length ∧ uint16 hi lo = rest.length) := by
        intro ⟨max, min, _⟩
        exact h (by omega)
      simp [wireOffers, fail]

theorem modelExec (l : Load .linuxRV) (s : State) (h : Loaded l s) :
    ∃ t, Steps l.actualEntry (callReturn l) s (trace (key l s)) t ∧
      Done l s s.cpu t (reference (key l s).bytes).2 := by
  let p := key l s
  let r := (view s s.cpu).byteAt
  have referenceWord : (reference p.bytes).2 = flag (wireOffers p.bytes) := by
    change flag (offersLibp2p p.bytes) = _
    exact congrArg flag (reference_correct p.bytes)
  have size : p.bytes.length = p.extent := sliceLength _ _ _
  have small : p.extent < 2^64 := BitVec.isLt (read s p.countPointer)
  obtain ⟨start⟩ := initial h
  change Initial h (decide (4 ≤ p.extent ∧ p.extent ≤ 65535)) at start
  by_cases good : 4 ≤ p.extent ∧ p.extent ≤ 65535
  · rw [decide_eq_true good] at start
    have lb : ¬ p.extent < 4 := by omega
    have ub : ¬ 65535 < p.extent := by omega
    let hi := UInt8.ofBitVec (r p.span)
    let lo := UInt8.ofBitVec (r (address p.span 1))
    let rest := slice r (address p.span 2) (p.extent-2)
    have bytes : p.bytes = hi :: lo :: rest := by
      have fit : p.extent - 2 + 2 = p.extent := by omega
      change slice r p.span p.extent = _
      rw [← fit, sliceFirst]
      simp [hi, lo, rest, address, fit]
    obtain ⟨head⟩ := header h start.cursor start.input good.1
    change Header start.cursor (decide (uint16 hi lo = p.extent-2)) at head
    by_cases exactLen : uint16 hi lo = p.extent - 2
    · rw [decide_eq_true exactLen] at head
      obtain ⟨t, suffix, facts⟩ := scanRun h (p.extent-2) 2 (p.extent-2) false
        (by omega) (by omega) (by omega) head.cursor head.input (by change 2 + (p.extent-2) ≤ p.extent; omega)
      have schedule := (start.path.trans head.path).steps suffix
      have lower : 2 ≤ p.extent - 2 := by omega
      have upper : p.extent - 2 ≤ 65533 := by omega
      have le : rest.length = p.extent-2 := sliceLength _ _ _
      refine ⟨t, ?_, ?_⟩
      · change Steps l.actualEntry (callReturn l) s (trace p) t
        simpa [trace, lb, ub, bytes, exactLen, le, List.append_assoc, p, r, rest] using schedule
      · change Done l s s.cpu t (reference p.bytes).2
        rw [referenceWord, bytes]
        simpa [wireOffers, le, lower, upper, exactLen, r, rest, p] using facts
    · rw [decide_eq_false exactLen] at head
      obtain ⟨t, suffix, facts⟩ := rejects h head.cursor head.input.out
      have schedule := (start.path.trans head.path).steps suffix
      have le : rest.length = p.extent-2 := sliceLength _ _ _
      refine ⟨t, ?_, facts.status, facts.returnPC, facts.frame, facts.kept, ?_⟩
      · change Steps l.actualEntry (callReturn l) s (trace p) t
        simpa [trace, lb, ub, bytes, exactLen, le, List.append_assoc, p] using schedule
      · have miss : (reference p.bytes).2 = 0 := by
          rw [referenceWord, bytes]
          simp [wireOffers, le, exactLen, flag]
        change t.cpu.mem = (patchWord s.cpu (s.physical p.output) (reference p.bytes).2).mem
        rw [miss]
        exact facts.memory.trans (patchWordMem head.input.mem _ _)
  · rw [decide_eq_false good] at start
    obtain ⟨t, suffix, facts⟩ := rejects h start.cursor start.input.out
    have schedule := start.path.steps suffix
    refine ⟨t, ?_, facts.status, facts.returnPC, facts.frame, facts.kept, ?_⟩
    · change Steps l.actualEntry (callReturn l) s (trace p) t
      by_cases low : p.extent < 4
      · simpa [trace, low, p] using schedule
      · have high : 65535 < p.extent := by omega
        simpa [trace, low, high, List.append_assoc, p] using schedule
    · change t.cpu.mem = (patchWord s.cpu (s.physical p.output) (reference p.bytes).2).mem
      rw [referenceWord, wireOnBoundsFalse p size good]
      exact facts.memory.trans (patchWordMem start.input.mem _ _)

private theorem result {l : Load .linuxRV} {s t : State} {events : List Access} (h : Loaded l s)
    (run : Steps l.actualEntry (callReturn l) s events t) :
    events = trace (key l s) ∧ Done l s s.cpu t (reference (key l s).bytes).2 := by
  obtain ⟨u, path, facts⟩ := modelExec l s h
  obtain ⟨rfl, rfl⟩ := deterministic run path
  exact ⟨rfl, facts⟩

theorem linux_equal : LinuxExpected := by
  apply completed
  · intro l s events t h run
    exact (result h run).2.status
  · intro l s events t h run
    have facts := (result h run).2
    exact patchResult h _ facts.frame facts.memory
  · intro l s events t h run e he
    rw [(result h run).1] at he
    obtain ⟨fetch, code, read, write, _⟩ := safeTrace (key l s) h.geometry (sliceLength _ _ _) e he
    exact ⟨fetch, code, read, write⟩
  · intro l s events t h run
    have facts := (result h run).2
    exact ⟨facts.returnPC, facts.frame⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec l s h
      exact ⟨t, run⟩
    · intro l s events t h run
      have eq := (result h run).1
      change events.length ≤ 25 + 30 * ((key l s).extent / 2)
      rw [eq]
      exact traceBound _ (sliceLength _ _ _)
  · intro l s events t h run
    exact (result h run).1
  · intro l s events t h run
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rw [(result h run).1] at he
    exact if_pos (safeTrace (key l s) h.geometry (sliceLength _ _ _) e he).2.2.2.2

end Quic.AlpnLibp2p.RISCV64
