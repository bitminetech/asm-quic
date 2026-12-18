import Expected.QuicOnStreamFrameRISCV64Engine
import Expected.QuicOnStreamFrameExecution

namespace Quic.OnStreamFrame.RISCV64

open Quic.OnStreamFrame.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.OnStreamFrame.RISCV64
