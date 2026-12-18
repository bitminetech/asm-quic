import Expected.QuicOnMaxStreamDataX86Engine
import Expected.QuicOnMaxStreamDataExecution

namespace Quic.OnMaxStreamData.X86_64

open Quic.OnMaxStreamData.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.OnMaxStreamData.X86_64
