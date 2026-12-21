import Expected.QuicStreamTellRISCV64Engine
import Expected.QuicStreamTellExecution

namespace Quic.StreamTell.RISCV64

open Quic.StreamTell.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.StreamTell.RISCV64
