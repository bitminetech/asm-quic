import Expected.QuicOnStreamWriteX86Engine
import Expected.QuicOnStreamWriteExecution

namespace Quic.OnStreamWrite.X86_64

open Quic.OnStreamWrite.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.OnStreamWrite.X86_64
