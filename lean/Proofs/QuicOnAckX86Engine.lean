import Expected.QuicOnAckX86Engine
import Expected.QuicOnAckExecution

namespace Quic.OnAck.X86_64

open Quic.OnAck.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.OnAck.X86_64
