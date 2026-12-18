import Expected.QuicOnStopSendingX86Engine
import Expected.QuicOnStopSendingExecution

namespace Quic.OnStopSending.X86_64

open Quic.OnStopSending.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.OnStopSending.X86_64
