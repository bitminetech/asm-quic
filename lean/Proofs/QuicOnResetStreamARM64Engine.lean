import Expected.QuicOnResetStreamARM64Engine
import Expected.QuicOnResetStreamExecution

namespace Quic.OnResetStream.ARM64

open Quic.OnResetStream.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, rfl⟩ := h
  obtain ⟨other, rfl⟩ := h'
  refine ⟨rfl, ?_⟩
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other <;> simp_all <;> congr

end Quic.OnResetStream.ARM64
