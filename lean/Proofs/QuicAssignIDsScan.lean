import Proofs.QuicAssignIDsReference

namespace Quic.AssignIDs

abbrev Flag := Nat × Bool

def pendingSlot (entry : Flag) : Option Nat :=
  if entry.2 then some entry.1 else none

def oldestFirst (links : List Flag) : List Nat :=
  links.reverse.filterMap pendingSlot

def scan (selected : Option Nat) : List Flag → Option Nat
  | [] => selected
  | head :: rest => scan ((pendingSlot head).or selected) rest

theorem scan_oldest (selected : Option Nat) (links : List Flag) :
    scan selected links = (oldestFirst links).head?.or selected := by
  induction links generalizing selected with
  | nil => rfl
  | cons row links ih =>
    rw [scan, ih]
    simp only [oldestFirst, List.reverse_cons, List.filterMap_append, List.head?_append]
    cases h : (links.reverse.filterMap pendingSlot).head? <;>
      cases hr : pendingSlot row <;> simp [hr, Option.or]

def clear (slot : Nat) (links : List Flag) : List Flag :=
  links.map fun row => (row.1, row.2 && row.1 != slot)

@[simp] theorem clear_keeps_slots (slot : Nat) (links : List Flag) :
    (clear slot links).map Prod.fst = links.map Prod.fst := by
  simp [clear, List.map_map, Function.comp_def]

theorem clear_pending_slots (links : List Flag) (slot : Nat) :
    (clear slot links).filterMap pendingSlot =
      (links.filterMap pendingSlot).filter (· != slot) := by
  induction links with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨n,b⟩
    unfold clear at ih ⊢
    cases b <;> by_cases h : n = slot <;> simp [pendingSlot, h, ih]

theorem clear_oldestFirst (links : List Flag) (slot : Nat) :
    oldestFirst (clear slot links) = (oldestFirst links).filter (· != slot) := by
  unfold oldestFirst
  rw [clear, ← List.map_reverse]
  exact clear_pending_slots links.reverse slot

theorem filter_ne_of_not_mem {xs : List Nat} {slot : Nat} (h : slot ∉ xs) :
    xs.filter (· != slot) = xs := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    have hn : n ≠ slot := by
      intro eq
      exact h (by simp [eq])
    have ht : slot ∉ ns := fun mem => h (by simp [mem])
    simp [hn, ih ht]

theorem clear_oldest_reduces {xs : List Flag} {slot : Nat} {tail : List Nat}
    (hs : oldestFirst xs = slot :: tail) (unique : (oldestFirst xs).Nodup) :
    oldestFirst (clear slot xs) = tail := by
  rw [clear_oldestFirst, hs]
  rw [hs, List.nodup_cons] at unique
  simp [filter_ne_of_not_mem unique.1]

theorem pending_slots (input : Input) :
    (pending input).map Stream.slot =
      oldestFirst (input.newestFirst.map fun s => (s.slot, s.id.isNone)) := by
  simp only [pending, oldestFirst, ← List.map_reverse]
  induction input.newestFirst.reverse with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons, List.filter_cons, List.filterMap_cons, pendingSlot]
    cases row.id.isNone <;> simp [ih]

theorem pendingSublist (links : List Flag) :
    (links.filterMap pendingSlot).Sublist (links.map Prod.fst) := by
  induction links with
  | nil => exact .slnil
  | cons row rest ih =>
    cases hb : row.2
    · simpa [pendingSlot, hb] using ih.cons row.1
    · simpa [pendingSlot, hb] using ih.cons₂ row.1

theorem oldestNodup {links : List Flag} (unique : (links.map Prod.fst).Nodup) :
    (oldestFirst links).Nodup := by
  have reverse : (links.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse]
    unfold List.Nodup at *
    rw [List.pairwise_reverse]
    exact unique.imp (fun h => Ne.symm h)
  exact reverse.sublist (pendingSublist links.reverse)

theorem pendingMem {links : List Flag} {slot : Nat} (member : slot ∈ oldestFirst links) :
    (slot,true) ∈ links := by
  obtain ⟨row, hrow, eq⟩ := List.mem_filterMap.mp member
  rcases row with ⟨idx, bit⟩
  cases bit
  · simp [pendingSlot] at eq
  · have heq : idx = slot := by simpa [pendingSlot] using eq
    subst idx
    exact List.mem_reverse.mp hrow

theorem clearMem {links : List Flag} {slot : Nat} {row : Flag}
    (member : row ∈ clear slot links) :
    ∃ original ∈ links, original.1 = row.1 ∧ (row.2 = true → original.2 = true) := by
  obtain ⟨original, belongs, eq⟩ := List.mem_map.mp member
  have hf := congrArg (fun x : Flag => x.1) eq
  refine ⟨original, belongs, hf, ?_⟩
  intro hr
  have hv : (original.2 && original.1 != slot) = true := (congrArg Prod.snd eq).trans hr
  exact (Bool.and_eq_true_iff.mp hv).1

end Quic.AssignIDs
