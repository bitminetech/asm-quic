import Proofs.QuicDerTimeWorkspace

namespace Quic.DerTime.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

theorem field_test (p : Profile) (b : Buffers) (i : Nat) (hi : i < 6) :
    decide (b.field p (i+1) ≠ b.stage p + 64) = decide (i+1 < 6) := by
  have ord : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases ord with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Buffers.field] <;> bv_omega

theorem count_step (n i : Nat) : count n (i+1) = 2 := by simp [count]

end Quic.DerTime.Registered
