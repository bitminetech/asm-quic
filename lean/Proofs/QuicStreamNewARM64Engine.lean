import Expected.QuicStreamNewARM64Engine
import Proofs.QuicStreamNewDeterminism

namespace Quic.StreamNew.ARM64

open Quic.StreamNew.Registered

theorem deterministic : Deterministic engine := by
  intro part base s e u e' u' h h'
  obtain ⟨step, rfl⟩ := h
  obtain ⟨other, rfl⟩ := h'
  refine ⟨rfl, ?_⟩
  have noExtern : (code part base).externAt? s.pc = none := by cases part <;> rfl
  cases step <;> cases other <;> simp_all <;> congr

end Quic.StreamNew.ARM64
