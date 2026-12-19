import Expected.QuicAckFrameRISCV64Engine
import Expected.QuicAckFrameExecution

namespace Quic.AckFrame.RISCV64

open Quic.AckFrame.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.AckFrame.RISCV64
