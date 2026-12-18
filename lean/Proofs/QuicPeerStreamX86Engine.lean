import Expected.QuicPeerStreamX86Engine
import Expected.QuicPeerStreamExecution

namespace Quic.PeerStream.X86_64

open Quic.PeerStream.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.PeerStream.X86_64
