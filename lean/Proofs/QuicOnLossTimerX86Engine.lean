import Expected.QuicOnLossTimerX86Engine
import Expected.QuicOnLossTimerExecution

namespace Quic.OnLossTimer.X86_64

open Quic.OnLossTimer.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.OnLossTimer.X86_64
