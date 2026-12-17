import Expected.QuicConnFreeX86Engine
import Proofs.QuicConnFreeDeterminism

namespace Quic.ConnFree.X86_64

open Quic.ConnFree.Registered

theorem deterministic : Deterministic engine := by
  intro part base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.ConnFree.X86_64
