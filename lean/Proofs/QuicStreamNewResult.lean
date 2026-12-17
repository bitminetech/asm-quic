import Proofs.QuicStreamNewValues

namespace Quic.StreamNew

open Quic.HeapAlloc

variable {l : Layout} {m r : Bytes} {i n j : Nat} {xs : List Nat}

theorem other_slot (b : StreamFree.Bounds l.base n) (neq : j ≠ i) (m r : Bytes)
    (off w : Nat) (ok : off + w ≤ 352) :
    readLE (install l m r i) (l.base.slot j + off) w = readLE m (l.base.slot j + off) w := by
  apply readFrame
  · unfold StreamFree.Layout.slot StreamAt.slotOffset StreamAt.stride
    omega
  · exact Or.inr (Nat.le_trans (root_before b j) (Nat.le_add_right _ _))

theorem field_word (b : StreamFree.Bounds l.base n) (ok : i < l.count) (m r : Bytes)
    (p v : Nat) (mem : (⟨p, 8, v⟩ : Write) ∈ fields l m (decode r) i) :
    readLE (install l m r i) p 8 = v :=
  exact_value b ok m r ⟨p, 8, v⟩ mem

theorem created (input : Input l n m r xs) (pick : selected l m = some (i * StreamAt.stride)) :
    Created l m (install l m r i) xs i := by
  obtain ⟨j, eq, valid, free, prior⟩ := first pick
  have ij : i = j := by unfold StreamAt.stride at eq; omega
  subst j
  have b := input.bounds
  have unused := fresh input free
  refine ⟨⟨valid, free, prior⟩, retained b _ _ _ input.header,
    List.nodup_cons.mpr ⟨unused, input.unique⟩, ?_, generation b m r i, frame l m r i⟩
  refine .cons ?_ valid (live b _ _ _) ?_ ?_
  · exact field_word b valid m r _ _ (by simp [fields])
  · exact field_word b valid m r _ _ List.mem_cons_self
  · apply input.links.rebase
    · exact Eq.trans (field_word b valid m r (l.base.next i) (readLE m l.base.root 8)
        (by simp [fields, StreamFree.Layout.next])) input.links.front_eq
    · intro j hj
      have neq : j ≠ i := fun eq => unused (eq ▸ hj)
      unfold StreamFree.Layout.next
      exact ⟨other_slot b neq m r 4 4 (by decide), other_slot b neq m r 8 8 (by decide),
        other_slot b neq m r 24 8 (by decide)⟩

theorem outcomes (input : Input l n m r xs) :
    (¬ enough l m ∧ status l m = 1 ∧ result l m r = m) ∨
    (enough l m ∧ status l m = 0 ∧ ∃ i, Created l m (result l m r) xs i) := by
  by_cases ok : enough l m
  · obtain ⟨s, i, _, pick, eq⟩ := success (r := r) ok
    exact .inr ⟨ok, s, i, by rw [eq]; exact created input pick⟩
  · exact .inl ⟨ok, failure ok⟩

theorem public_selection {other : Bytes}
    (same : ∀ i < l.count, (readLE m (l.base.slot i + 4) 4 = 0 ↔
      readLE other (l.base.slot i + 4) 4 = 0)) :
    selected l m = selected l other := by
  unfold selected AllocSlot.select
  have choices (a : List Nat) (valid : ∀ i ∈ a, i < l.count) :
      a.find? (AllocSlot.available (table l m) StreamAt.stride) =
      a.find? (AllocSlot.available (table l other) StreamAt.stride) := by
    induction a with
    | nil => rfl
    | cons i a ih =>
      have eq : AllocSlot.available (table l m) StreamAt.stride i =
          AllocSlot.available (table l other) StreamAt.stride i := by
        rw [availability, availability, Bool.eq_iff_iff]
        simpa only [beq_iff_eq] using same i (valid i List.mem_cons_self)
      simp only [List.find?_cons, eq, ih (fun j hj => valid j (List.mem_cons_of_mem _ hj))]
  rw [choices _ (fun _ h => List.mem_range.mp h)]

end Quic.StreamNew
