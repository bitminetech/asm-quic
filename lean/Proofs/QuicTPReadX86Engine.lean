import Expected.QuicTPReadX86Engine
import Expected.QuicTPReadExecution

namespace Quic.TPRead.X86_64

open Quic.TPRead.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.TPRead.X86_64
