import Expected.QuicConnFreeARM64Engine
import Proofs.QuicConnFreeDeterminism

namespace Quic.ConnFree.ARM64

open Quic.ConnFree.Registered

theorem deterministic : Deterministic engine := by
  intro part base s e u e' u' h h'
  obtain ⟨step, rfl⟩ := h
  obtain ⟨other, rfl⟩ := h'
  refine ⟨rfl, ?_⟩
  have noExtern : (code part base).externAt? s.pc = none := by cases part <;> rfl
  cases step <;> cases other <;> simp_all <;> congr

end Quic.ConnFree.ARM64
