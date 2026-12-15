import Proofs.QuicStreamResetLocalWindow

namespace Quic.StreamResetLocal.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)

variable {profile : Profile} {p : Buffers}

def changed (profile : Profile) (p : Buffers) (v : Address) := ¬ untouched profile p v

theorem localChange (profile : Profile) (v : Address) (hit : allowed p v) : changed profile p v := by
  intro kept
  exact hit.elim kept.2.1 kept.1

theorem Geometry.stackKept (g : Geometry profile p) (v : Address)
    (hit : (p.stackRead profile).Contains v) : D.untouched profile (p.drop profile) v :=
  ⟨fun h => g.stateApart _ (by simp) v h hit,g.outerStack _ (by simp) v hit,
    g.outerStack ((p.receiver profile).stackWrite profile) (by simp) v hit⟩

theorem childStack {v : Address} (h : ((p.drop profile).stackWrite profile).Contains v) :
    ((p.drop profile).stackRead profile).Contains v := by
  refine ⟨h.1,Nat.lt_of_lt_of_le h.2 ?_⟩
  change _ + _ ≤ _ + (_ + profile.stack)
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem rxStack {v : Address} (h : ((p.receiver profile).stackWrite profile).Contains v) :
    ((p.receiver profile).stackRead profile).Contains v := by
  refine ⟨h.1,Nat.lt_of_lt_of_le h.2 ?_⟩
  change _ + _ ≤ _ + (_ + profile.stack)
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem Geometry.codeKept (g : Geometry profile p) (v : Address)
    (hit : (p.code profile).Contains v) : ¬ changed profile p v := by
  intro bad
  exact bad ⟨fun h => g.codeSafe v hit (Or.inr h),fun h => g.codeSafe v hit (Or.inl h),
    fun h => g.outerCode _ (by simp) v hit (childStack h),
    fun h => g.outerCode _ (by simp) v hit (rxStack h)⟩

theorem Geometry.inputKept (g : Geometry profile p) (v : Address)
    (hit : p.offsetRegion.Contains v ∨ p.errorRegion.Contains v) : untouched profile p v := by
  refine ⟨fun h => g.inputSafe hit (Or.inr h),fun h => g.inputSafe hit (Or.inl h),?_,?_⟩
  · intro w
    exact hit.elim (fun h => g.child.offsetApart _ (by simp) v h (childStack w))
      (fun h => g.errorApart _ (by simp) v h (childStack w))
  · intro w
    exact hit.elim (fun h => g.room.arguments v h (rxStack w))
      (fun h => g.errorApart _ (by simp) v h (rxStack w))

end Quic.StreamResetLocal.Registered
