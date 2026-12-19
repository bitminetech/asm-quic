import Expected.QuicTPWriteX86Engine
import Expected.QuicTPWriteExecution

namespace Quic.TPWrite.X86_64

open Quic.TPWrite.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.TPWrite.X86_64
