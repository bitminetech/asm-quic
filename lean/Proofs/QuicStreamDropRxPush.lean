import Proofs.QuicStreamDropRxListEncoding

namespace Quic.StreamDropRx

open Quic.HeapAlloc Quic.HeapFree

theorem push_encoding {m : Bytes} {n : Nat} (heap : Heap m n) {a : Block}
    (member : a ∈ heap.blocks) (allocated : a.free = false) (before : Bytes) :
    let r := coalesce heap (heap.top - a.order) a.offset a.order
    let xs := heap.freeList r.order
    ListEncoding before heap.start r.order xs →
      ListEncoding (applyWrites (push heap.start xs r.offset r.order) before)
        heap.start r.order (r.offset :: xs) := by
  intro r xs enc
  let z := r.offset
  let k := r.order
  let s := heap.start
  let h := Quic.HeapAlloc.headField k
  let hdr := s + z
  let mark := ([⟨hdr, 4, k⟩, ⟨hdr + 4, 4, 1⟩] : List Write)
  let nw : Write := ⟨nextWord s z, 8, link xs.head?⟩
  let pw : Write := ⟨prevWord s z, 8, noBlock⟩
  let tail : List Write := xs.head?.toList.map fun p => ⟨prevWord s p, 8, z⟩
  let last : Write := ⟨h, 8, z⟩
  let prefixWrites := mark ++ [nw, pw]
  let M := applyWrites prefixWrites before
  let N := applyWrites tail M
  have total : applyWrites (push s xs z k) before = last.apply N := by
    simp [push, last, N, M, prefixWrites, mark, nw, pw, tail, hdr, h,
      nextWord, prevWord, applyWrites, List.foldl_append, List.foldl_cons]
  have kLt : k < 64 := Nat.lt_of_le_of_lt (finalOrder_le heap member) heap.maximum
  have hSafe : h + 8 ≤ s := head_fits_heap heap kLt
  have cap : n < 256 ^ 8 := heap.sizeWord ▸ readLE_bound m 0 8
  have part : Partition heap.top (released r a heap.blocks) := released_partition heap member
  have root : Release.root r ∈ released r a heap.blocks := List.mem_cons_self
  have rootFits := (part.aligned _ root).2.fits
  change z + blockBytes k ≤ blockBytes heap.top at rootFits
  have within := heap.containsHeap.2
  have zFits : z < 256 ^ 8 := by
    have pos := blockBytes_pos k
    omega
  have rootWordFits : link xs.head? < 256 ^ 8 := link_fits heap (fun q hit => listed_fits heap (List.mem_of_head? hit))
  have zBig : 64 ≤ blockBytes k := block_min (part.aligned _ root).1
  have zNew : z ∉ xs := by
    have nd : (releasedList r heap.freeList k).Nodup := releasedList_nodup heap allocated member k
    rw [releasedList, if_pos rfl] at nd
    exact (List.nodup_cons.mp nd).1
  have apart (p : Nat) (inList : p ∈ xs) :
      z + 24 ≤ p ∨ p + 24 ≤ z := by
    have inNew : p ∈ releasedList r heap.freeList k := by
      rw [releasedList, if_pos rfl]
      exact List.mem_cons_of_mem _ inList
    have kept := (lists_refine_partition heap allocated k p).mp inNew
    have disj := part.apart root kept (by
      intro eq
      have zo : z = p := congrArg Block.offset eq
      exact zNew (zo ▸ inList))
    change z + blockBytes k ≤ p ∨ p + blockBytes k ≤ z at disj
    omega
  have tailWord (q : Nat) (base : Nat) (offset : base = nextWord s q ∨ base = prevWord s q)
      (qMem : q ∈ xs) (except : base = nextWord s q ∨ xs.head? ≠ some q) :
      readLE N base 8 = readLE M base 8 := by
    apply read_unchanged
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    have found := Option.mem_toList.mp hp
    have pMem := List.mem_of_head? found
    rcases offset with rfl | rfl
    · exact word_apart_value (same_order_words_apart heap pMem qMem (i := 16) (j := 8)
        (by decide) (Or.inr (Or.inr (by decide))))
    · have pNe : p ≠ q := by
        intro eq
        subst p
        rcases except with impossible | no
        · unfold prevWord nextWord at impossible
          omega
        · exact no found
      exact word_apart_value (same_order_words_apart heap pMem qMem (i := 16) (j := 16)
        (by decide) (Or.inl pNe))
  have preOld (q : Nat) (hq : q ∈ xs) (j : Nat) (within : j + 8 ≤ 24) :
      readLE M (s + q + j) 8 = readLE before (s + q + j) 8 := by
    apply read_unchanged
    intro w hw
    simp only [prefixWrites, mark, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;>
      have separation := apart q hq <;>
      unfold WriteApart nextWord prevWord at * <;> (try dsimp [hdr, nw, pw, nextWord, prevWord]) <;> omega
  have tailRoot (j : Nat) (fit : j + 8 ≤ 24) :
      readLE N (s + z + j) 8 = readLE M (s + z + j) 8 := by
    apply read_unchanged
    intro w hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    have found := List.mem_of_head? (Option.mem_toList.mp hq)
    have disj := apart q found
    unfold WriteApart prevWord
    dsimp
    omega
  rw [total]
  constructor
  · exact write_word N h z zFits
  · intro i q iq
    cases i with
    | zero =>
      change some z = some q at iq
      cases iq
      have nwSeen := read_after_last mark [pw] before nw (by
        intro w hw
        simp only [List.mem_singleton] at hw
        subst w
        exact Or.inr (by dsimp [nw, pw, nextWord, prevWord]; omega))
      have pwSeen := read_after_last (mark ++ [nw]) [] before pw (by simp)
      have first : readLE M (nextWord s z) 8 = link xs.head? := by
        change readLE M (nextWord s z) 8 = link xs.head? % 256 ^ 8 at nwSeen
        rwa [Nat.mod_eq_of_lt rootWordFits] at nwSeen
      have second : readLE M (prevWord s z) 8 = link none := by
        change readLE (applyWrites ((mark ++ [nw]) ++ [pw]) before) (prevWord s z) 8 =
          noBlock % 256 ^ 8 at pwSeen
        exact pwSeen
      change WordAt (last.apply N) (nextWord s z) (link xs[0]?) ∧
        WordAt (last.apply N) (prevWord s z) (link none)
      unfold WordAt
      rw [write_other _ _ _ _ (Or.inl (by dsimp [last, nextWord]; omega)),
        write_other _ _ _ _ (Or.inl (by dsimp [last, prevWord]; omega))]
      exact ⟨(tailRoot 8 (by decide)).trans (first.trans (congrArg link List.head?_eq_getElem?)),
        (tailRoot 16 (by decide)).trans second⟩
    | succ i =>
      have old : xs[i]? = some q := iq
      have inList := List.mem_of_getElem? old
      obtain ⟨nextVal, prevVal⟩ := enc.links i q old
      simp only [List.getElem?_cons_succ, Nat.add_one_ne_zero, if_false]
      rw [write_other _ _ _ _ (Or.inl (by dsimp [last, nextWord]; omega)),
        write_other _ _ _ _ (Or.inl (by dsimp [last, prevWord]; omega))]
      constructor
      · exact (tailWord q _ (Or.inl rfl) inList (Or.inl rfl)).trans
          ((preOld q inList 8 (by decide)).trans nextVal)
      · cases i with
        | zero =>
          have H : xs.head? = some q := List.head?_eq_getElem?.trans old
          have singleton : tail = [⟨prevWord s q, 8, z⟩] := by simp [tail, H]
          change readLE (applyWrites tail M) (prevWord s q) 8 = z
          rw [singleton]
          exact write_word M (prevWord s q) z zFits
        | succ i =>
          have different := unequal_at_index (heap.listed k).1 old (by omega : i + 1 ≠ 0)
          have no : xs.head? ≠ some q := by rwa [List.head?_eq_getElem?]
          rw [tailWord q _ (Or.inr rfl) inList (Or.inr no)]
          change readLE M (s + q + 16) 8 = link xs[i]?
          rw [preOld q inList 16 (by decide)]
          simpa using prevVal

end Quic.StreamDropRx
