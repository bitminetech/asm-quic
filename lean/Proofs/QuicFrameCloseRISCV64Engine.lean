import Expected.QuicFrameCloseRISCV64Engine
import Expected.QuicFrameCloseExecution

namespace Quic.FrameClose.RISCV64

open Quic.FrameClose.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.FrameClose.RISCV64
