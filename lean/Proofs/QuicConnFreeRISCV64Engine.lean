import Expected.QuicConnFreeRISCV64Engine
import Proofs.QuicConnFreeDeterminism

namespace Quic.ConnFree.RISCV64

open Quic.ConnFree.Registered

theorem deterministic : Deterministic engine := by
  intro part base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.ConnFree.RISCV64
