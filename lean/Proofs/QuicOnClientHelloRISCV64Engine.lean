import Expected.QuicOnClientHelloRISCV64Engine
import Expected.QuicOnClientHelloExecution

namespace Quic.OnClientHello.RISCV64

open Quic.OnClientHello.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, pc, cur, rfl⟩ := h
  obtain ⟨step', pc', cur', rfl⟩ := h'
  cases Option.some.inj (cur.symm.trans cur')
  rw [step] at step'
  cases step'
  exact ⟨rfl, rfl⟩

end Quic.OnClientHello.RISCV64
