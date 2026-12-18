import Expected.QuicOnStopSendingRISCV64Engine
import Expected.QuicOnStopSendingExecution

namespace Quic.OnStopSending.RISCV64

open Quic.OnStopSending.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.OnStopSending.RISCV64
