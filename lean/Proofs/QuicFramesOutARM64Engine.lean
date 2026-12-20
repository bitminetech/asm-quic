import Expected.QuicFramesOutARM64Engine
import Expected.QuicFramesOutExecution

namespace Quic.FramesOut.ARM64

open Quic.FramesOut.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, rfl⟩ := h
  obtain ⟨other, rfl⟩ := h'
  refine ⟨rfl, ?_⟩
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other <;> simp_all <;> congr

end Quic.FramesOut.ARM64
