import Expected.QuicSegmentAddARM64Engine
import Expected.QuicSegmentAddExecution

namespace Quic.SegmentAdd.ARM64

open Quic.SegmentAdd.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, rfl⟩ := h
  obtain ⟨other, rfl⟩ := h'
  refine ⟨rfl, ?_⟩
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other <;> simp_all <;> congr

end Quic.SegmentAdd.ARM64
