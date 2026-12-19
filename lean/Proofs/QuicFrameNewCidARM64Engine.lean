import Expected.QuicFrameNewCidARM64Engine
import Expected.QuicFrameNewCidExecution

namespace Quic.FrameNewCid.ARM64

open Quic.FrameNewCid.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, rfl⟩ := h
  obtain ⟨other, rfl⟩ := h'
  refine ⟨rfl, ?_⟩
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other <;> simp_all <;> congr

end Quic.FrameNewCid.ARM64
