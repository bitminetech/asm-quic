import Expected.QuicStreamFrameRISCV64Engine
import Expected.QuicStreamFrameExecution

namespace Quic.StreamFrame.RISCV64

open Quic.StreamFrame.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.StreamFrame.RISCV64
