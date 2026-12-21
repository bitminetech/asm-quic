import Expected.QuicPacketBuildRISCV64Engine
import Expected.QuicPacketBuildExecution

namespace Quic.PacketBuild.RISCV64

open Quic.PacketBuild.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.PacketBuild.RISCV64
