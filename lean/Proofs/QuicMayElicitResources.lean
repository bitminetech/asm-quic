import Expected.QuicMayElicitResources

namespace Quic.MayElicit.Resources

open Quic.Baseline Quic.Put24.Contract

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

private theorem checked (p : Profile) : (schedule p).all (Span.ok p) = true := by
  cases p <;> decide +kernel

private theorem bounds (l : Lease p k g) : Bounds p k g := by
  intro s hs
  have ok := List.all_eq_true.mp (checked p) s hs
  simp only [Span.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at ok
  obtain ⟨⟨⟨perm, positive⟩, fits⟩, limit⟩ := ok
  have valid := l.valid s.area
  unfold Region.Valid region at valid
  simp only at valid
  refine ⟨?_, ?_, ?_⟩
  · have small : s.off < 2 ^ 64 := by omega
    have sum : (k.base s.area).toNat + s.off < 2 ^ 64 := by omega
    simp only [Fits, region, Span.event, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum]
    omega
  · intro i hi
    have authorized := l.authorized s.area s.mode perm (s.off + i) (by omega)
      (by intro hw ha; rcases limit with (h | h) | h <;> first | contradiction | omega)
    rw [BitVec.ofNat_add] at authorized
    simpa only [Span.event, BitVec.add_assoc] using authorized
  · intro write
    rw [write] at perm
    simp only [permission, mutableArea, Bool.or_eq_true, beq_iff_eq] at perm
    rcases perm with stack | output
    · right
      exact ⟨stack, by rcases limit with (h | h) | h <;> first | contradiction | assumption⟩
    · exact .inl output

theorem scheduled_bounds : Expected := by
  intro p
  refine ⟨?_, ?_, ?_, fun _ _ => bounds, ?_⟩
  · cases p <;> decide +kernel
  · cases p <;> decide +kernel
  · cases p <;> decide +kernel
  · intro t env k k' h
    subst k'
    exact ⟨rfl, rfl⟩

end Quic.MayElicit.Resources
