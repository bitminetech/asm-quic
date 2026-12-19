import Expected.QuicAckFrameX86Engine
import Expected.QuicAckFrameExecution

namespace Quic.AckFrame.X86_64

open Quic.AckFrame.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.AckFrame.X86_64
