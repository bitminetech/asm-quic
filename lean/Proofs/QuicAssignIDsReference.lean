import Requirements.QuicAssignIDs

namespace Quic.AssignIDs

def pending (input : Input) : List Stream :=
  input.newestFirst.reverse.filter fun stream => stream.id.isNone

def eligible (input : Input) : List Stream :=
  (pending input).take (input.peerLimit.val - input.opened)

theorem assignments_length (input : Input) :
    (reference input).assignments.length =
      min (input.peerLimit.val - input.opened) (pending input).length := by
  simp [reference, pending, List.length_take]

theorem opened_count (input : Input) :
    (reference input).opened = input.opened + (reference input).assignments.length := rfl

theorem opened_valid {input : Input} (h : Valid input) :
    (reference input).opened ≤ input.peerLimit.val := by
  rw [opened_count, assignments_length]
  have hOpened := h.2.1
  have := Nat.min_le_left (input.peerLimit.val - input.opened) (pending input).length
  omega

theorem assignment_at {input : Input} {i : Nat} (hi : i < (reference input).assignments.length) :
    ∃ h : i < (eligible input).length,
      ((reference input).assignments[i]).slot = ((eligible input)[i]).slot ∧
      ((reference input).assignments[i]).id = 4 * (input.opened + i) +
        (if input.server then 1 else 0) := by
  have h : i < (eligible input).length := by
    simpa [reference, eligible, pending] using hi
  refine ⟨h, ?_⟩
  simp only [reference, List.getElem_map, List.getElem_zipIdx]
  exact ⟨rfl, trivial⟩

theorem assignment_pending {input : Input} {assignment : Assignment}
    (h : assignment ∈ (reference input).assignments) :
    ∃ stream ∈ input.newestFirst, stream.slot = assignment.slot ∧ stream.id = none := by
  obtain ⟨i, hi, ha⟩ := List.getElem_of_mem h
  obtain ⟨he, hslot, _⟩ := assignment_at hi
  have helem := List.getElem_mem he
  have hp : (eligible input)[i] ∈ pending input :=
    (List.take_sublist _ _).subset helem
  have hp := List.mem_filter.mp hp
  exact ⟨_, List.mem_reverse.mp hp.1, hslot.symm.trans (congrArg Assignment.slot ha),
    Option.isNone_iff_eq_none.mp hp.2⟩

theorem assignment_id_valid {input : Input} (h : Valid input) {assignment : Assignment}
    (hm : assignment ∈ (reference input).assignments) : assignment.id < 2 ^ 62 := by
  obtain ⟨i, hi, ha⟩ := List.getElem_of_mem hm
  obtain ⟨_, _, hID⟩ := assignment_at hi
  have hLimit : input.peerLimit.val ≤ 2 ^ 60 := h.1
  have ho := opened_valid h
  rw [opened_count] at ho
  rw [← ha, hID]
  cases input.server <;> simp_all <;> omega

end Quic.AssignIDs
