import Expected.QuicOnEEX86Engine
import Expected.QuicOnEEExecution

namespace Quic.OnEE.X86_64

open Quic.OnEE.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.OnEE.X86_64
