import Expected.QuicRecordSentARM64Engine
import Expected.QuicRecordSentExecution

namespace Quic.RecordSent.ARM64

open Quic.RecordSent.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, rfl⟩ := h
  obtain ⟨other, rfl⟩ := h'
  refine ⟨rfl, ?_⟩
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other <;> simp_all <;> congr

end Quic.RecordSent.ARM64
