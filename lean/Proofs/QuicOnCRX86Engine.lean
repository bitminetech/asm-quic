import Expected.QuicOnCRX86Engine
import Expected.QuicOnCRExecution

namespace Quic.OnCR.X86_64

open Quic.OnCR.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.OnCR.X86_64
