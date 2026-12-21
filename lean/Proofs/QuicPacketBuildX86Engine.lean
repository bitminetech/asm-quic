import Expected.QuicPacketBuildX86Engine
import Expected.QuicPacketBuildExecution

namespace Quic.PacketBuild.X86_64

open Quic.PacketBuild.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.PacketBuild.X86_64
