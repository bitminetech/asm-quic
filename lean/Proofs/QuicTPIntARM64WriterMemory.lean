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

end Quic.TPInt.ARM64
