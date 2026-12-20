import Expected.QuicFramesOutRISCV64Engine
import Expected.QuicFramesOutExecution

namespace Quic.FramesOut.RISCV64

open Quic.FramesOut.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.FramesOut.RISCV64
