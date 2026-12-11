import Expected.QuicTPIntARM64WriterMemory
import Proofs.QuicTPIntARM64Writer

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

theorem writer_memory_equal : WriterMemoryExpected := by
  intro base stage s e
  obtain ⟨initial, setup, entry, memory, stack, _, _, output, link, value, capacity, _⟩ :=
    writer_equal base stage s e
  obtain ⟨ret, leaf, model⟩ := Quic.Vput.ARM64.expectedRun (writerBase base) initial entry
  have widths := Quic.Vput.ARM64.width_range (Quic.Vput.ARM64.value initial)
  have fits : ¬ (Quic.Vput.ARM64.available initial).toNat <
      Quic.Vput.widthClass (Quic.Vput.ARM64.value initial) := by
    rw [capacity]
    rcases widths with h | h | h | h <;> rw [h] <;> decide
  rw [if_neg fits] at model
  obtain ⟨status, data, pc, running, sp, _, _⟩ := model
  have resultMemory : ret.mem = writerResultMemory s := by
    rw [show Quic.Vput.ARM64.output initial = s.sp + 48 from output, memory, value] at data
    rw [value] at widths
    unfold writerResultMemory
    rcases widths with w | w | w | w <;> rw [w] at data ⊢ <;> exact data
  exact ⟨initial, ret, _, setup, leaf, resultMemory, status, pc.trans link, sp.trans stack,
    running.trans entry.running⟩

private theorem fetchedDeterministic {base : Word} {s t u : State} {leftObs rightObs : List Observation}
    (left : Fetched base s leftObs t) (right : Fetched base s rightObs u)
    (length : leftObs.length = rightObs.length) : t = u := by
  induction left generalizing u rightObs with
  | done =>
    cases right with
    | done => rfl
    | next => simp at length
  | next live lookup walk ih =>
    cases right with
    | done => simp at length
    | next _ lookup' walk' =>
      have same := Option.some.inj (lookup.symm.trans lookup')
      subst same
      exact ih walk' (by simpa using length)

theorem writer_memory_reference_equal : WriterMemoryReferenceExpected := by
  intro base stage s e
  obtain ⟨a, ret, trace, ran, leaf, mem, _⟩ := writer_memory_equal base stage s e
  obtain ⟨a', ret', trace', ran', leaf', status, pc, sp, live, width, wireBytes, regs⟩ :=
    through_writer_equal base stage s e
  have same := fetchedDeterministic ran ran' rfl
  subst a'
  have result := Option.some.inj (leaf.symm.trans leaf')
  cases result
  exact ⟨a, ret, trace, ran, leaf, mem, status, pc, sp, live, width, wireBytes, regs⟩

end Quic.TPInt.ARM64
