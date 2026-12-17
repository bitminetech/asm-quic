import Expected.QuicStreamNewRISCV64Engine
import Proofs.QuicStreamNewDeterminism

namespace Quic.StreamNew.RISCV64

open Quic.StreamNew.Registered

theorem deterministic : Deterministic engine := by
  intro part base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.StreamNew.RISCV64
