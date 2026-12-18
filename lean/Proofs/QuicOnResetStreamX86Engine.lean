import Expected.QuicOnResetStreamX86Engine
import Expected.QuicOnResetStreamExecution

namespace Quic.OnResetStream.X86_64

open Quic.OnResetStream.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.OnResetStream.X86_64
