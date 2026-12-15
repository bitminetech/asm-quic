import Proofs.QuicHeapAllocActions

namespace Quic.HeapAlloc.Carve
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

variable {mem : Bytes} {extent top base want order n : Nat} {bs : List Block} {b c : Block}

variable {h : Heap mem extent} {w : Write} {j : Nat}

def ValidWrite (h : Heap mem extent) (base want order : Nat) (x : Write) :=
  Field extent h.start h.top (replacement base want order h.blocks) (updated h base want order) x ∧
  (x.width = 4 ∨ x.width = 8) ∧ x.value < 2^(8*x.width)

theorem newBlock (ch : Choice h base want order) (lo : want ≤ j) (hi : j < order)
    (mem : w ∈ announce h.start base j) : ValidWrite h base want order w := by
  have hb := memberUpper ch lo hi
  have one := singleton ch lo hi
  have index : (updated h base want order j)[0]? = some (base + blockBytes j) := by rw [one];rfl
  have empty : link (updated h base want order j)[0+1]? = noBlock := by rw [one];rfl
  have val : link (updated h base want order j).head? = base + blockBytes j := by rw [one];rfl
  have bound := (replace h ch.found ch.lo ch.le).sized _ hb
  have small : base + blockBytes j < 2^64 := by
    have fits : base + blockBytes j + blockBytes j ≤ blockBytes h.top := bound.2.2.2
    have := block_max h.maximum
    omega
  have word : j < 64 := Nat.lt_trans hi (Nat.lt_of_le_of_lt ch.hi h.maximum)
  simp only [announce,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact ⟨.inr ⟨_,hb,.level⟩,.inl rfl,show j < 2^32 by omega⟩
  · exact ⟨.inr ⟨_,hb,.flag⟩,.inl rfl,show 1 < 2^32 by decide⟩
  · rw [← empty]
    exact ⟨.inr ⟨_,hb,.next 0 index rfl⟩,.inr rfl,by rw [empty];exact (show noBlock < 2^64 by decide)⟩
  · exact ⟨.inr ⟨_,hb,.prev 0 index rfl⟩,.inr rfl,show noBlock < 2^64 by decide⟩
  · refine ⟨?_,.inr rfl,small⟩
    rw [← val]
    exact .inl (.head _ word)

theorem markBlock (ch : Choice h base want order)
    (mem : w ∈ mark h.start base want (used (replacement base want order h.blocks))) :
    ValidWrite h base want order w := by
  have hb : lower base want ∈ replacement base want order h.blocks := List.mem_cons_self
  have word : want < 64 := Nat.lt_of_le_of_lt (Nat.le_trans ch.le ch.hi) h.maximum
  simp only [mark,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨.inr ⟨_,hb,.level⟩,.inl rfl,show want < 2^32 by omega⟩
  · exact ⟨.inr ⟨_,hb,.flag⟩,.inl rfl,show 0 < 2^32 by decide⟩
  · exact ⟨.inl .bytes,.inr rfl,usedFits (replace h ch.found ch.lo ch.le) h.maximum⟩

theorem tailFirst {xs : List Nat} {p : Nat} (eq : xs.head? = some p) : xs[0]? = some p := by
  cases xs with
  | nil => cases eq
  | cons a l => exact eq

theorem unlinkBlock (ch : Choice h base want order)
    (hw : w ∈ unlink h.start order (h.freeList order).tail.head?) :
    ValidWrite h base want order w := by
  have word := Nat.lt_of_le_of_lt ch.hi h.maximum
  have first := atOrder h base want order
  unfold unlink at hw
  rcases List.mem_cons.mp hw with rfl|hw
  · have fit : link (h.freeList order).tail.head? < 2^64 := by
      cases e : (h.freeList order).tail.head? with
      | none => decide
      | some p =>
        have small := noSentinel h (List.mem_of_mem_tail (List.mem_of_getElem? (tailFirst e)))
        exact Nat.lt_trans small (show noBlock < 2^64 by decide)
    refine ⟨?_,.inr rfl,fit⟩
    rw [← first]
    exact .inl (.head _ word)
  · split at hw
    · cases hw
    rename_i ne
    cases e : (h.freeList order).tail.head? with
    | none => rw [e] at ne;exact False.elim (ne rfl)
    | some p =>
      rw [e] at hw
      obtain rfl := List.mem_singleton.mp hw
      have index : (updated h base want order order)[0]? = some p := by
        rw [first];exact tailFirst e
      have hb := ((listed ch order).2 p).mpr (List.mem_of_getElem? index)
      exact ⟨.inr ⟨_,hb,.prev 0 index rfl⟩,.inr rfl,show noBlock < 2^64 by decide⟩

theorem writesValid (ch : Choice h base want order) (hw : w ∈ actions h base want order) :
    ValidWrite h base want order w := by
  rcases (actionMem ch).mp hw with (head|⟨_,lo,hi,split⟩)|last
  · exact unlinkBlock ch head
  · exact newBlock ch lo hi split
  · exact markBlock ch last

end Quic.HeapAlloc.Carve
