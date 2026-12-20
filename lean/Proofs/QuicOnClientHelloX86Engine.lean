import Expected.QuicOnClientHelloX86Engine
import Expected.QuicOnClientHelloExecution

namespace Quic.OnClientHello.X86_64

open Quic.OnClientHello.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.OnClientHello.X86_64
