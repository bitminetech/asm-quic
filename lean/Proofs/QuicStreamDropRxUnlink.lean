import Proofs.QuicStreamDropRxHeader

namespace Quic.StreamDropRx

open Quic.HeapAlloc Quic.HeapFree

def WordAt (m : Bytes) (a v : Nat) : Prop := readLE m a 8 = v

theorem write_other (m : Bytes) (w : Write) (base width : Nat) (apart : WriteApart w base width) :
    readLE (w.apply m) base width = readLE m base width := by
  apply read_unchanged [w] m base width
  intro w' mem
  simpa using (List.mem_singleton.mp mem ▸ apart)

theorem write_word (m : Bytes) (a v : Nat) (fits : v < 256 ^ 8) :
    WordAt ((⟨a, 8, v⟩ : Write).apply m) a v :=
  (read_write_eq m ⟨a, 8, v⟩).trans (Nat.mod_eq_of_lt fits)

theorem link_fits {m : Bytes} {n : Nat} (h : Heap m n) {opt : Option Nat}
    (options : ∀ q, opt = some q → q < n) :
    link opt < 256 ^ 8 := by
  cases opt with
  | none => decide
  | some q =>
    have cap : n < 256 ^ 8 := h.sizeWord ▸ readLE_bound m 0 8
    exact Nat.lt_trans (options q rfl) cap

theorem listed_fits {m : Bytes} {n : Nat} (h : Heap m n) {k q : Nat}
    (mem : q ∈ h.freeList k) : q < n := by
  have heap := h.containsHeap.2
  have block := (block_bounds h ((h.listed k).2.2 q mem)).2
  change h.start + q + 24 ≤ n at block
  omega

theorem same_order_words_apart {m : Bytes} {n : Nat} (h : Heap m n) {k p q : Nat}
    (a : p ∈ h.freeList k) (b : q ∈ h.freeList k) {i j w v : Nat}
    (bounds : i + w ≤ 24 ∧ j + v ≤ 24)
    (different : p ≠ q ∨ i + w ≤ j ∨ j + v ≤ i) :
    WriteApart ⟨h.start + p + i, w, 0⟩ (h.start + q + j) v := by
  by_cases pNe : p ≠ q
  · have pb := (h.listed k).2.2 p a
    have qb := (h.listed k).2.2 q b
    have apart := blocks_apart h pb qb (fun eq => pNe (congrArg Block.offset eq))
    have size : 64 ≤ blockBytes k := block_min (h.headers _ pb).1
    change p + blockBytes k ≤ q ∨ q + blockBytes k ≤ p at apart
    unfold WriteApart
    dsimp
    omega
  · have same : p = q := Classical.byContradiction pNe
    rcases different.resolve_left pNe with fw | bw
    · exact Or.inl (by dsimp; omega)
    · exact Or.inr (by dsimp; omega)

theorem word_apart_value {off width val addr size : Nat}
    (h : WriteApart ⟨off, width, 0⟩ addr size) : WriteApart ⟨off, width, val⟩ addr size := h

theorem head_fits_heap {m : Bytes} {n : Nat} (h : Heap m n) {k : Nat} (bound : k < 64) :
    Quic.HeapAlloc.headField k + 8 ≤ h.start :=
  Nat.le_trans (Quic.HeapAlloc.head_fits bound) h.containsHeap.1

def nextWord (start off : Nat) : Nat := start + off + 8
def prevWord (start off : Nat) : Nat := start + off + 16

/-- Only list members' fields and the list head are in scope for these
    observations. Together with the index identities for erase, this is the
    byte-level description of the unlink. -/
structure OrderEffects (m : Bytes) (hstart : Nat) (k : Nat) (xs : List Nat)
    (p n : Option Nat) (after : Bytes) : Prop where
  head : readLE after (Quic.HeapAlloc.headField k) 8 =
    if p.isNone then link n else readLE m (Quic.HeapAlloc.headField k) 8
  next : ∀ q ∈ xs, readLE after (nextWord hstart q) 8 =
    if p = some q then link n else readLE m (nextWord hstart q) 8
  previous : ∀ q ∈ xs, readLE after (prevWord hstart q) 8 =
    if n = some q then link p else readLE m (prevWord hstart q) 8

set_option maxHeartbeats 850000 in
theorem unlink_effect {m : Bytes} {n : Nat} (heap : Heap m n) {k z : Nat}
    (member : z ∈ heap.freeList k) (before : Bytes) :
    let xs := heap.freeList k
    let pn := neighbors xs z
    OrderEffects before heap.start k xs pn.1 pn.2 (applyWrites (unlink heap.start k xs z) before) := by
  intro xs pn
  let start := heap.start
  let hdr := Quic.HeapAlloc.headField k
  have lt : k < 64 := Nat.lt_of_le_of_lt (heap.headers _ ((heap.listed k).2.2 z member)).2.1 heap.maximum
  have headSafe : hdr + 8 ≤ start := head_fits_heap heap lt
  let p := pn.1
  let next := pn.2
  have prevMem (q : Nat) (found : p = some q) : q ∈ xs := neighbors_prev found
  have nextMem (q : Nat) (found : next = some q) : q ∈ xs := neighbors_next found
  have pv := link_fits heap (fun q found => listed_fits heap (prevMem q found))
  have nv := link_fits heap (fun q found => listed_fits heap (nextMem q found))
  let a : Write := ⟨p.elim hdr (nextWord start), 8, link next⟩
  let flag : Write := ⟨start + z + 4, 4, 0⟩
  let back : List Write := next.toList.map fun q => ⟨prevWord start q, 8, link p⟩
  let M := a.apply before
  let N := applyWrites back M
  have sequence : applyWrites (unlink start k xs z) before = flag.apply N := by
    simp [unlink, pn, p, next, start, hdr, a, back, M, N, flag,
      applyWrites, prevWord, List.foldl_append, List.foldl_cons]
    rfl
  have flagHead : WriteApart flag hdr 8 := Or.inr (by dsimp [flag]; omega)
  have flagNext (q : Nat) (mem : q ∈ xs) : WriteApart flag (nextWord start q) 8 :=
    word_apart_value (same_order_words_apart heap member mem (i := 4) (j := 8)
      (by decide) (Or.inr (Or.inl (by decide))))
  have flagPrev (q : Nat) (mem : q ∈ xs) : WriteApart flag (prevWord start q) 8 :=
    word_apart_value (same_order_words_apart heap member mem (i := 4) (j := 16)
      (by decide) (Or.inr (Or.inl (by decide))))
  have backHead : readLE N hdr 8 = readLE M hdr 8 := by
    apply read_unchanged
    intro w hw
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
    exact Or.inr (by dsimp [prevWord]; omega)
  have backNext (q : Nat) (mem : q ∈ xs) :
      readLE N (nextWord start q) 8 = readLE M (nextWord start q) 8 := by
    apply read_unchanged
    intro w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    have listed := nextMem u (Option.mem_toList.mp hu)
    exact word_apart_value (same_order_words_apart heap listed mem (i := 16) (j := 8)
      (by decide) (Or.inr (Or.inr (by decide))))
  have backPrev (q : Nat) (mem : q ∈ xs) :
      readLE N (prevWord start q) 8 =
        if next = some q then link p else readLE M (prevWord start q) 8 := by
    by_cases affected : next = some q
    · have seq : back = [⟨prevWord start q, 8, link p⟩] := by simp [back, affected]
      change readLE (applyWrites back M) (prevWord start q) 8 = _
      rw [seq, if_pos affected]
      exact write_word M (prevWord start q) (link p) pv
    · rw [if_neg affected]
      apply read_unchanged
      intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      have eq := Option.mem_toList.mp hu
      have listed := nextMem u eq
      exact word_apart_value (same_order_words_apart heap listed mem (i := 16) (j := 16)
        (by decide) (Or.inl (fun same => affected (same ▸ eq))))
  rw [sequence]
  change OrderEffects before start k xs p next (flag.apply N)
  refine ⟨?_, ?_, ?_⟩
  · rw [write_other _ _ _ _ flagHead, backHead]
    cases prevEq : p with
    | none =>
      simp only [Option.isNone_none, if_true]
      change readLE (a.apply before) hdr 8 = _
      have aw : a = ⟨hdr, 8, link next⟩ := by simp [a, prevEq]
      rw [aw]
      exact write_word before hdr (link next) nv
    | some q =>
      simp only [Option.isNone_some, Bool.false_eq_true, if_false]
      exact write_other _ _ _ _ (Or.inr (by simp [a, prevEq, nextWord]; omega))
  · intro q mem
    rw [write_other _ _ _ _ (flagNext q mem), backNext q mem]
    by_cases affected : p = some q
    · rw [if_pos affected]
      change readLE (a.apply before) (nextWord start q) 8 = _
      have aw : a = ⟨nextWord start q, 8, link next⟩ := by simp [a, affected]
      rw [aw]
      exact write_word before (nextWord start q) (link next) nv
    · rw [if_neg affected]
      cases prevEq : p with
      | none =>
        exact write_other _ _ _ _ (Or.inl (by simp [a, prevEq, nextWord]; omega))
      | some u =>
        have une : u ≠ q := fun eq => affected (eq ▸ prevEq)
        have ap := word_apart_value (val := link next)
          (same_order_words_apart heap (prevMem u prevEq) mem (i := 8) (j := 8) (w := 8) (v := 8)
            (by decide) (Or.inl une))
        exact write_other _ _ _ _ (by simpa [a, prevEq, nextWord] using ap)
  · intro q mem
    rw [write_other _ _ _ _ (flagPrev q mem), backPrev q mem]
    by_cases changed : next = some q
    · simp only [if_pos changed]
    simp only [if_neg changed]
    cases prevEq : p with
    | none =>
      exact write_other _ _ _ _ (Or.inl (by simp [a, prevEq, prevWord]; omega))
    | some u =>
      have ap := word_apart_value (val := link next)
        (same_order_words_apart heap (prevMem u prevEq) mem (i := 8) (j := 16) (w := 8) (v := 8)
          (by decide) (Or.inr (Or.inl (by decide))))
      exact write_other _ _ _ _ (by simpa [a, prevEq, nextWord, prevWord] using ap)

end Quic.StreamDropRx
