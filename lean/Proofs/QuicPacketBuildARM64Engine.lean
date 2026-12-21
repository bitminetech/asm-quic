import Expected.QuicPacketBuildARM64Engine
import Expected.QuicPacketBuildExecution

namespace Quic.PacketBuild.ARM64

open Quic.PacketBuild.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, rfl⟩ := h
  obtain ⟨other, rfl⟩ := h'
  refine ⟨rfl, ?_⟩
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other <;> simp_all <;> congr

end Quic.PacketBuild.ARM64
