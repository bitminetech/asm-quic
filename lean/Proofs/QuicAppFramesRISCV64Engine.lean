import Expected.QuicAppFramesRISCV64Engine
import Expected.QuicAppFramesExecution

namespace Quic.AppFrames.RISCV64

open Quic.AppFrames.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.AppFrames.RISCV64
