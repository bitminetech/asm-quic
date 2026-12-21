import Proofs.QuicOnAckGrowthLink

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.CCAcked (TraceEvent relativeAddress divisionSites)

/-- Each offset names a return instruction in the linked congestion helper. -/
def ReturnsAt (base : Address) (offsets : List Nat) (pc : Address) : Bool :=
  offsets.contains (pc-base).toNat

def EndsWith (stop : Address → Bool) : List TraceEvent → Prop
  | [] => False
  | e::es => if stop e.1 then es = [] else EndsWith stop es

variable {stop : Address → Bool} {xs ys : List TraceEvent} {e : TraceEvent}

theorem EndsWith.single (hit : stop e.1 = true) : EndsWith stop [e] := by
  rw [EndsWith,if_pos hit]

theorem EndsWith.step (miss : stop e.1 = false) (tail : EndsWith stop xs) :
    EndsWith stop (e::xs) := by
  simp only [EndsWith,miss,Bool.false_eq_true,↓reduceIte]
  exact tail

theorem EndsWith.branch {q : Prop} [Decidable q]
    (yes : EndsWith stop xs) (no : EndsWith stop ys) :
    EndsWith stop (if q then xs else ys) := by split <;> assumption

theorem EndsWith.prefixed (before : ∀ e ∈ xs, stop e.1 = false)
    (tail : EndsWith stop ys) : EndsWith stop (xs ++ ys) := by
  induction xs with
  | nil => exact tail
  | cons x xs ih =>
    exact step (before x (by simp)) (ih fun y hy => before y (List.mem_cons_of_mem x hy))

theorem divisionMember (a b c : List Nat) (d r : Address) (n j : Nat)
    (h : j ∈ divisionSites a b c d n r) : j ∈ a ∨ j ∈ b ∨ j ∈ c := by
  induction n generalizing r with
  | zero => simp [divisionSites] at h
  | succ k ih =>
    rw [divisionSites] at h
    split at h <;> simp only [List.mem_append] at h
    · rcases h with ((ha|hb)|hc)|tail
      · exact .inl ha
      · exact .inr (.inl hb)
      · exact .inr (.inr hc)
      · exact ih _ tail
    rcases h with (ha|hc)|tail
    · exact .inl ha
    · exact .inr (.inr hc)
    · exact ih _ tail

theorem EndsWith.division {base : Address} {a b c pre post : List Nat} {d r : Address} {n : Nat}
    (before : ∀ j ∈ pre ++ a ++ b ++ c ++ post, stop (relativeAddress base j) = false)
    (tail : EndsWith stop ys) :
    EndsWith stop (((pre ++ divisionSites a b c d n r ++ post).map
      (fun i => (relativeAddress base i,none,none))) ++ ys) := by
  apply prefixed _ tail
  intro f hf
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
  apply before
  simp only [List.mem_append] at hi ⊢
  rcases hi with (h|h)|h
  · exact .inl (.inl (.inl (.inl h)))
  · rcases divisionMember _ _ _ _ _ _ _ h with ha|hb|hc
    · exact .inl (.inl (.inl (.inr ha)))
    · exact .inl (.inl (.inr hb))
    · exact .inl (.inr hc)
  · exact .inr h

theorem returnOffset (b : Address) (ds : List Nat) (i : Nat) :
    ReturnsAt b ds (relativeAddress b i) = ds.contains (BitVec.ofNat 64 i).toNat := by
  rw [ReturnsAt,relativeAddress,BitVec.add_comm,BitVec.add_sub_cancel]

theorem bodyOffset (b : Address) (ds : List Nat) (i j : Nat) :
    ReturnsAt b ds (relativeAddress (relativeAddress b i) j) =
      ds.contains (BitVec.ofNat 64 (i+j)).toNat := by
  rw [relativeAddress,relativeAddress,BitVec.add_assoc,← BitVec.ofNat_add]
  exact returnOffset b ds _

end Quic.OnAck.Registered
