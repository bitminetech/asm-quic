import Expected.QuicOnClientHelloARM64Engine
import Expected.QuicOnClientHelloExecution

namespace Quic.OnClientHello.ARM64

open Quic.OnClientHello.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, rfl⟩ := h
  obtain ⟨other, rfl⟩ := h'
  refine ⟨rfl, ?_⟩
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other <;> simp_all <;> congr

end Quic.OnClientHello.ARM64
