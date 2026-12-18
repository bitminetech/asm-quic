import Expected.QuicPeerStreamRISCV64Engine
import Expected.QuicPeerStreamExecution

namespace Quic.PeerStream.RISCV64

open Quic.PeerStream.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.PeerStream.RISCV64
