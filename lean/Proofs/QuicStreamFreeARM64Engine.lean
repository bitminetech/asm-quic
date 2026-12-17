import Expected.QuicStreamFreeARM64Engine
import Proofs.QuicStreamFreeDeterminism

namespace Quic.StreamFree.ARM64

open Quic.StreamFree.Registered

theorem deterministic : Deterministic engine := by
  intro part base s e u e' u' h h'
  obtain ⟨step, rfl⟩ := h
  obtain ⟨other, rfl⟩ := h'
  refine ⟨rfl, ?_⟩
  have noExtern : (code part base).externAt? s.pc = none := by cases part <;> rfl
  cases step <;> cases other <;> simp_all <;> congr

end Quic.StreamFree.ARM64
