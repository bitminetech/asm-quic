import Expected.QuicOnMaxStreamDataARM64Engine
import Expected.QuicOnMaxStreamDataExecution

namespace Quic.OnMaxStreamData.ARM64

open Quic.OnMaxStreamData.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨step, rfl⟩ := h
  obtain ⟨other, rfl⟩ := h'
  refine ⟨rfl, ?_⟩
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other <;> simp_all <;> congr

end Quic.OnMaxStreamData.ARM64
