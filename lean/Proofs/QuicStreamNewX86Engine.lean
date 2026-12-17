import Expected.QuicStreamNewX86Engine
import Proofs.QuicStreamNewDeterminism

namespace Quic.StreamNew.X86_64

open Quic.StreamNew.Registered

theorem deterministic : Deterministic engine := by
  intro part base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.StreamNew.X86_64
