import Proofs.QuicHeapAllocActionsValid

namespace Quic.HeapAlloc.Carve
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

variable {mem : Bytes} {extent top base want order n : Nat} {bs : List Block} {b c : Block}

variable {h : Heap mem extent} {w : Write}

theorem fixedReady (ch : Choice h base want order)
    (f : Fixed extent h.start h.top (replacement base want order h.blocks) (updated h base want order) w) :
    reads mem w ∨ w ∈ actions h base want order := by
  cases f with
  | size => exact .inl h.sizeWord
  | heap => exact .inl h.startWord
  | len => exact .inl h.size
  | bytes => exact .inr ((actionMem ch).mpr (.inr (by simp [mark])))
  | head j hi =>
    by_cases eq : j = order
    · subst j
      rw [atOrder]
      exact .inr ((actionMem ch).mpr (.inl (.inl List.mem_cons_self)))
    by_cases between : want ≤ j ∧ j < order
    · rw [singleton ch between.1 between.2]
      exact .inr ((actionMem ch).mpr (.inl (.inr ⟨j,between.1,between.2,by simp [announce,link]⟩)))
    rw [updated,if_neg eq,if_neg between]
    exact .inl (h.heads _ hi)

theorem nextReady (ch : Choice h base want order) {j i p : Nat}
    (found : (updated h base want order j)[i]? = some p) :
    let x : Write := ⟨h.start + p + 8,8,link (updated h base want order j)[i+1]?⟩
    reads mem x ∨ x ∈ actions h base want order := by
  dsimp only
  by_cases eq : j = order
  · subst j
    rw [atOrder] at found ⊢
    have old : (h.freeList order)[i+1]? = some p :=
      (congrArg (fun l => l[i+1]?) ch.head).trans found
    have get := (h.links _ _ _ old).1
    rw [ch.head] at get
    exact .inl get
  by_cases between : want ≤ j ∧ j < order
  · rw [singleton ch between.1 between.2] at found ⊢
    cases i with
    | succ i => simp at found
    | zero =>
      have : base + blockBytes j = p := Option.some.inj found
      subst p
      exact .inr ((actionMem ch).mpr (.inl (.inr ⟨j,between.1,between.2,by simp [announce,link]⟩)))
  rw [updated,if_neg eq,if_neg between] at found ⊢
  exact .inl (h.links _ _ _ found).1

theorem prevReady (ch : Choice h base want order) {j i p : Nat}
    (found : (updated h base want order j)[i]? = some p) :
    let x : Write := ⟨h.start + p + 16,8,link (if i = 0 then none else (updated h base want order j)[i-1]?)⟩
    reads mem x ∨ x ∈ actions h base want order := by
  dsimp only
  by_cases eq : j = order
  · subst j
    rw [atOrder] at found ⊢
    have old : (h.freeList order)[i+1]? = some p :=
      (congrArg (fun l => l[i+1]?) ch.head).trans found
    cases i with
    | zero =>
      have ne := Nat.ne_of_lt (noSentinel h (List.mem_of_getElem? old))
      have val : (h.freeList order).tail.head? = some p := by
        cases e : (h.freeList order).tail with
        | nil => rw [e] at found;cases found
        | cons a as => rw [e] at found;exact found
      right
      apply (actionMem ch).mpr
      left;left
      rw [unlink,val,show link (some p) = p by rfl,if_neg ne]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    | succ i =>
      have get := (h.links _ _ _ old).2
      rw [ch.head] at get
      exact .inl get
  by_cases between : want ≤ j ∧ j < order
  · rw [singleton ch between.1 between.2] at found ⊢
    cases i with
    | succ i => simp at found
    | zero =>
      have : base + blockBytes j = p := Option.some.inj found
      subst p
      exact .inr ((actionMem ch).mpr (.inl (.inr ⟨j,between.1,between.2,by simp [announce,link]⟩)))
  rw [updated,if_neg eq,if_neg between] at found ⊢
  exact .inl (h.links _ _ _ found).2

theorem fieldsReady (ch : Choice h base want order)
    (f : Field extent h.start h.top (replacement base want order h.blocks) (updated h base want order) w) :
    reads mem w ∨ w ∈ actions h base want order := by
  rcases f with f|⟨b,hb,f⟩
  · exact fixedReady ch f
  cases f with
  | next i found _ => exact nextReady ch found
  | prev i found _ => exact prevReady ch found
  | level | flag =>
    simp only [replacement,List.mem_cons,List.mem_append,pieces_mem] at hb
    rcases hb with rfl|⟨j,lo,hi,rfl⟩|old
    · exact .inr ((actionMem ch).mpr (.inr (by simp [mark,lower])))
    · have lt : j < order := by have := ch.le;omega
      exact .inr ((actionMem ch).mpr (.inl (.inr ⟨j,lo,lt,by simp [announce,upper]⟩)))
    · have beforeBlock := h.headers _ (List.mem_of_mem_erase old)
      first | exact .inl beforeBlock.2.2.2.2.1 | exact .inl beforeBlock.2.2.2.2.2

theorem Choice.after (ch : Choice h base want order) :
    Encoding (run mem (actions h base want order)) extent h.start h.top
      (replacement base want order h.blocks) (updated h base want order) :=
  preserve h (replace h ch.found ch.lo ch.le) (listed ch) (fun _ hw => writesValid ch hw)
    (fun _ f => fieldsReady ch f)

end Quic.HeapAlloc.Carve
