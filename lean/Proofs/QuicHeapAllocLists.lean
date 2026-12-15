import Proofs.QuicHeapAllocUsed

namespace Quic.HeapAlloc.Carve
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

variable {mem : Bytes} {extent top base want order n : Nat} {bs : List Block} {b c : Block}

structure Choice (h : Heap mem extent) (base want order : Nat) : Prop where
  lo : minimumOrder ≤ want
  le : want ≤ order
  hi : order ≤ h.top
  found : source base order ∈ h.blocks
  head : h.freeList order = base :: (h.freeList order).tail
  empty : ∀ j, want ≤ j → j < order → h.freeList j = []

variable {h : Heap mem extent}

theorem list_zero (h : Heap mem extent) {j : Nat} (bound : j < 64)
    (empty : readLE mem (headField j) 8 = noBlock) : h.freeList j = [] := by
  rw [h.heads _ bound] at empty
  cases eq : h.freeList j with
  | nil => rfl
  | cons a vals =>
    rw [eq] at empty
    change a = noBlock at empty
    have present := (h.listed j).2.2 a (by rw [eq];simp)
    have fit := (h.headers _ present).2.2.2.1
    change a + blockBytes j ≤ blockBytes h.top at fit
    have := block_max h.maximum
    unfold noBlock at empty
    omega

theorem choose (ok : select mem (blockBytes h.top) n = some (want,order,base)) :
    Choice h base want order := by
  obtain ⟨req,le,hi,small,eq,ne⟩ := selection_bounds ok
  have selected := selected_free h small (by rw [← eq];exact ne)
  rw [← eq] at selected
  refine ⟨(request_some req).1,le,hi,selected.1,?_,?_⟩
  · have head := selected.2
    cases e : h.freeList order with
    | nil => rw [e] at head;cases head
    | cons a as =>
      rw [e] at head
      have : a = base := Option.some.inj head
      rw [this];rfl
  · intro j lo lt
    exact list_zero h (by omega) (selection_minimal ok _ lo lt)

def updated (h : Heap mem extent) (base want order j : Nat) : List Nat :=
  if j = order then (h.freeList j).tail
  else if want ≤ j ∧ j < order then [base+blockBytes j]
  else h.freeList j

theorem oldMem (_ch : Choice h base want order) {p j : Nat} :
    source p j ∈ h.blocks.erase (source base order) ↔ p ∈ h.freeList j ∧ ¬(p = base ∧ j = order) := by
  have head : source p j ∈ h.blocks ↔ p ∈ h.freeList j :=
    ⟨fun m => (h.listed j).2.1 _ m rfl rfl,fun m => (h.listed j).2.2 _ m⟩
  have same : source p j = source base order ↔ p = base ∧ j = order := by simp [source]
  by_cases eq : source p j = source base order
  · have gone : source base order ∉ h.blocks.erase (source base order) := h.uniqueBlock.not_mem_erase
    simp only [eq,gone,same.mp eq,and_true,not_true_eq_false,and_false]
  · rw [List.mem_erase_of_ne eq,head]
    simp [mt same.mpr eq]

theorem listed (ch : Choice h base want order) (j : Nat) :
    (updated h base want order j).Nodup ∧
    ∀ p, source p j ∈ replacement base want order h.blocks ↔ p ∈ updated h base want order j := by
  have nd := (h.listed j).1
  constructor
  · unfold updated
    split
    · exact nd.tail
    split
    · simp
    exact nd
  intro p
  have diff : source p j ≠ lower base want := by simp [lower,source]
  have extra : source p j ∈ pieces base want (order-want) ↔
      want ≤ j ∧ j < order ∧ p = base + blockBytes j := by
    rw [pieces_mem,Nat.add_sub_of_le ch.le]
    constructor
    · rintro ⟨k,lo,hi,eq⟩
      obtain ⟨e,rfl⟩ : p = base + blockBytes k ∧ j = k := by simpa [source,upper] using eq
      exact ⟨lo,hi,e⟩
    · rintro ⟨lo,lt,rfl⟩;exact ⟨j,lo,lt,rfl⟩
  rw [replacement,List.mem_cons,List.mem_append,extra,oldMem ch,updated]
  by_cases atHead : j = order
  · subst j
    have tail := (List.nodup_cons.mp (ch.head ▸ nd : (base :: (h.freeList order).tail).Nodup)).1
    have mem : p ∈ h.freeList order ↔ p = base ∨ p ∈ (h.freeList order).tail :=
      (congrArg (fun l => p ∈ l) ch.head).to_iff.trans List.mem_cons
    simp only [diff,false_or,Nat.lt_irrefl,false_and,and_false,mem,if_true,and_true]
    by_cases eq : p = base
    · subst p;simp [tail]
    simp [eq]
  · rw [if_neg atHead]
    by_cases between : want ≤ j ∧ j < order
    · simp [between.1,between.2,ch.empty _ between.1 between.2,diff]
    · rw [if_neg between]
      simp [diff,atHead,show ¬ (want ≤ j ∧ j < order ∧ p = base + blockBytes j) from
        fun a => between ⟨a.1,a.2.1⟩]

end Quic.HeapAlloc.Carve
