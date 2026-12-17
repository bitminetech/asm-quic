import Expected.QuicStreamFreeX86Engine
import Proofs.QuicStreamFreeDeterminism

namespace Quic.StreamFree.X86_64

open Quic.StreamFree.Registered

theorem deterministic : Deterministic engine := by
  intro part base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.StreamFree.X86_64
