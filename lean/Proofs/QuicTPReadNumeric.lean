import Proofs.QuicTPReadLimitSlot

namespace Quic.TPRead.Registered

def numeric (q : Pending) (key : Nat) : Prop :=
  simple q key ∨ (IntegerID key ∧ key ∉ q.seen)

theorem numeric_iff (q : Pending) (key : Nat) :
    numeric q key ↔ key ∈ q.seen ∨ key ∉ [0,2,15,16] := by
  constructor
  · rintro (h|⟨kind,_⟩)
    · rcases h with big|⟨_,seen⟩|option
      · right;simp;omega
      · exact .inl seen
      · right;simp;omega
    · have := kind.scalar
      simp at this ⊢
      omega
  · intro h
    by_cases seen : key ∈ q.seen
    · by_cases big : 16 < key
      · exact .inl (.inl big)
      · exact .inl (.inr (.inl ⟨by omega,seen⟩))
    by_cases known : key ≤ 16
    · by_cases option : key = 12 ∨ key = 13
      · exact .inl (.inr (.inr option))
      · refine .inr ⟨⟨known,?_⟩,seen⟩
        have other := h.resolve_left seen
        simp at other ⊢
        omega
    · exact .inl (.inl (by omega))

theorem erased_limits {q q' : Pending} (eq : erase q = erase q') : q.limits = q'.limits := by
  have same := congrArg Pending.limits eq
  exact same

theorem numericExample (c : Context) :
    Stops numeric c {} [11,2,64,65,3,1,0] := by
  refine .next (key := 11) (v := [64,65]) (xs := [3,1,0])
    (next := {seen := [11],limits := {delay := 65000}}) rfl
    ((numeric_iff _ _).mpr (.inr (by decide))) rfl ?_
  exact .rejected (key := 3) (v := [0]) (xs := []) rfl
    ((numeric_iff _ _).mpr (.inr (by decide))) rfl

end Quic.TPRead.Registered
