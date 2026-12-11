import Reference.QuicStreamFind
import Init.Omega
import Init.Data.List.Erase

namespace Quic.StreamFind

structure Visit where
  index : Word
  hit : Bool
  deriving DecidableEq

/-- A table walk with a proof-only ranking budget. The assembly follows the
    sentinel with no counter. On a legitimate chain the budget cannot truncate
    a live entry. -/
def walk (table : Table) (id : Word) : Nat → Word → List Visit × Option Word
  | 0, _ => ([], none)
  | fuel + 1, cursor =>
      if cursor = noneWord then ([], none)
      else if table.id cursor = id then ([⟨cursor, true⟩], some cursor)
      else
        let (seen, found) := walk table id fuel (table.next cursor)
        (⟨cursor, false⟩ :: seen, found)

/-- The observed earlier through the first hit, or the whole list on a miss. -/
def visits (id : Word) : List Slot → List Visit
  | [] => []
  | slot :: tail =>
      if slot.id = id then [⟨slot.index, true⟩]
      else ⟨slot.index, false⟩ :: visits id tail

theorem walk_eq (table : Table) (id : Word) (count : Nat) (slots : List Slot)
    (links : Links table count slots) (fuel : Nat) (enough : slots.length ≤ fuel) :
    walk table id fuel (head slots) = (visits id slots, (first id slots).map Slot.index) := by
  induction links generalizing fuel with
  | empty => cases fuel <;> simp [walk, head, visits, first]
  | @cons slot tail bound nonsentinel idAt next linked ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have tailFuel : tail.length ≤ fuel := by simpa using enough
      by_cases hit : slot.id = id
      · simp [walk, head, visits, first, nonsentinel, idAt, hit]
      · simp [walk, head.eq_2, visits, first, nonsentinel, idAt, hit, next, ih fuel tailFuel]

theorem first_miss (id : Word) (slots : List Slot) :
    first id slots = none ↔ ∀ slot ∈ slots, slot.id ≠ id := by
  induction slots with
  | nil => simp [first]
  | cons slot tail ih =>
    by_cases hit : slot.id = id
    · simp [first, hit]
    · simp [first, hit] at ih ⊢

theorem first_hit (id : Word) (slots : List Slot) (slot : Slot) :
    first id slots = some slot ↔
      ∃ earlier suffix, slots = earlier ++ slot :: suffix ∧ slot.id = id ∧
        ∀ prior ∈ earlier, prior.id ≠ id := by
  constructor
  · intro found
    induction slots with
    | nil => simp [first] at found
    | cons current tail ih =>
      by_cases hit : current.id = id
      · have equal : current = slot := by simpa [first, hit] using found
        subst current
        exact ⟨[], tail, rfl, hit, by simp⟩
      · have tailFound : first id tail = some slot := by simpa [first, hit] using found
        obtain ⟨earlier, suffix, list, same, before⟩ := ih tailFound
        refine ⟨current :: earlier, suffix, congrArg (List.cons current) list, same, ?_⟩
        intro prior member
        rcases List.mem_cons.mp member with rfl | rest
        · exact hit
        · exact before prior rest
  · rintro ⟨earlier, suffix, rfl, same, before⟩
    induction earlier with
    | nil => simp [first, same]
    | cons head earlier ih =>
      have headMiss := before head List.mem_cons_self
      have earlierMiss : ∀ prior ∈ earlier, prior.id ≠ id :=
        fun prior member => before prior (List.mem_cons_of_mem _ member)
      simpa [first, headMiss] using ih earlierMiss

theorem visits_bound (id : Word) (slots : List Slot) : (visits id slots).length ≤ slots.length := by
  induction slots with
  | nil => simp [visits]
  | cons slot tail ih => by_cases hit : slot.id = id <;> simp [visits, hit, ih]

theorem linked_indices {table : Table} {count : Nat} {slots : List Slot}
    (links : Links table count slots) {slot : Slot} (member : slot ∈ slots) :
    slot.index.toNat < count := by
  induction links with
  | empty => cases member
  | @cons first tail bound nonsentinel id next rest ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact bound
    · exact ih member

private theorem length_le_of_nodup_subset (xs ys : List Word) (distinct : xs.Nodup)
    (subset : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have ⟨headFresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    have member : x ∈ ys := subset x List.mem_cons_self
    have tailSubset : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y inside
      have different : y ≠ x := by
        intro equal
        subst y
        exact headFresh inside
      exact (List.mem_erase_of_ne different).mpr (subset y (List.mem_cons_of_mem _ inside))
    have reduced := ih (ys.erase x) tailDistinct tailSubset
    rw [List.length_erase_of_mem member] at reduced
    have nonempty : 0 < ys.length := List.length_pos_of_mem member
    simp only [List.length_cons]
    omega

/-- Distinct live indices in the bounded stream table give a uniform
    bound on traversal, independently of the locations of intermediate slots. -/
theorem length_bound_of_acyclic {table : Table} {count : Nat} {slots : List Slot}
    (linked : Links table count slots) (acyclic : (slots.map Slot.index).Nodup) :
    slots.length ≤ count := by
  let indices := (List.range count).map (BitVec.ofNat 64)
  have includes : ∀ x ∈ slots.map Slot.index, x ∈ indices := by
    intro x inside
    obtain ⟨slot, member, equal⟩ := List.mem_map.mp inside
    subst x
    exact List.mem_map.mpr ⟨slot.index.toNat,
      List.mem_range.mpr (linked_indices linked member), by simp⟩
  simpa [indices] using length_le_of_nodup_subset (slots.map Slot.index) indices acyclic includes

theorem visits_indices {id : Word} {slots : List Slot} {visit : Visit}
    (member : visit ∈ visits id slots) : ∃ slot ∈ slots, visit.index = slot.index := by
  induction slots with
  | nil => cases member
  | cons slot tail ih =>
    by_cases hit : slot.id = id
    · simp [visits, hit] at member
      subst visit
      exact ⟨slot, List.mem_cons_self, rfl⟩
    · simp only [visits, hit, ↓reduceIte, List.mem_cons] at member
      rcases member with rfl | member
      · exact ⟨slot, List.mem_cons_self, rfl⟩
      · obtain ⟨other, membership, eq⟩ := ih member
        exact ⟨other, List.mem_cons_of_mem _ membership, eq⟩

/-- The arithmetic used by all three implementations computes the portable
    offset and fits inside the independently established state extent. -/
theorem offset_eq (table index : Word) :
    index * 352 + table = StreamAt.result table index := by
  apply BitVec.eq_of_toNat_eq
  simp [StreamAt.result, StreamAt.slotOffset, StreamAt.stride, BitVec.toNat_add,
    BitVec.toNat_mul, Nat.add_mod_mod, Nat.add_comm]

theorem slot_fits {table index : Word} (layout : StreamAt.Layout table index) :
    (layout.stateBase + StreamAt.result table index).toNat + 352 ≤
      layout.stateBase.toNat + layout.heapOffset ∧
    layout.stateBase.toNat ≤ (layout.stateBase + StreamAt.result table index).toNat := by
  have inside : StreamAt.slotOffset table.toNat index.toNat + 352 ≤ layout.heapOffset := by
    have indexed := layout.indexInTable
    have extent := layout.tableExtent
    unfold StreamAt.slotOffset StreamAt.stride at *
    omega
  have extent := layout.stateExtent
  have heap := layout.heapInState
  have strict : layout.stateBase.toNat + StreamAt.slotOffset table.toNat index.toNat < 2 ^ 64 := by
    omega
  have noWrap : StreamAt.slotOffset table.toNat index.toNat < 2 ^ 64 := by omega
  simp [StreamAt.result, BitVec.toNat_add, Nat.mod_eq_of_lt noWrap, Nat.mod_eq_of_lt strict]
  omega

theorem field_fits {table index : Word} (layout : StreamAt.Layout table index) (field : Nat)
    (fieldBound : field + 8 ≤ 352) :
    let address := layout.stateBase + StreamAt.result table index + BitVec.ofNat 64 field
    layout.stateBase.toNat ≤ address.toNat ∧ address.toNat + 8 ≤ layout.stateBase.toNat + layout.stateSize := by
  have fits := slot_fits layout
  have extent := layout.stateExtent
  have heap := layout.heapInState
  have noWrap : (layout.stateBase + StreamAt.result table index).toNat + field < 2 ^ 64 := by omega
  change layout.stateBase.toNat ≤
    ((layout.stateBase + StreamAt.result table index).toNat + (BitVec.ofNat 64 field).toNat) % (2 ^ 64) ∧
    ((layout.stateBase + StreamAt.result table index).toNat + (BitVec.ofNat 64 field).toNat) % (2 ^ 64) + 8 ≤
      layout.stateBase.toNat + layout.stateSize
  rw [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show field < 2 ^ 64 by omega), Nat.mod_eq_of_lt noWrap]
  omega

theorem fuel_decreases (table : Table) (count : Nat) (slot : Slot) (tail : List Slot)
    (links : Links table count (slot :: tail)) :
    table.next (head (slot :: tail)) = head tail ∧
      Links table count tail ∧ tail.length < (slot :: tail).length := by
  cases links with
  | cons _ _ _ next rest => exact ⟨next, rest, by simp⟩

end Quic.StreamFind
