import Expected.QuicStreamFreeRISCV64Engine
import Proofs.QuicStreamFreeDeterminism

namespace Quic.StreamFree.RISCV64

open Quic.StreamFree.Registered

theorem deterministic : Deterministic engine := by
  intro part base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.StreamFree.RISCV64
