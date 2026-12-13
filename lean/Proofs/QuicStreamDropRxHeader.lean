import Proofs.QuicStreamDropRxAllocator

namespace Quic.StreamDropRx

open Quic.HeapAlloc Quic.HeapFree

theorem Partition.apart {top : Nat} {bs : List Block} (h : Partition top bs)
    {b c : Block} (mb : b ∈ bs) (mc : c ∈ bs) (ne : b ≠ c) :
    b.offset + blockBytes b.order ≤ c.offset ∨ c.offset + blockBytes c.order ≤ b.offset := by
  have different (p : Nat) (bc : b.covers p) (cc : c.covers p) : False := by
    have inside := Nat.lt_of_lt_of_le bc.2 (h.aligned b mb).2.fits
    obtain ⟨r, _, _, uniqueness⟩ := h.complete p inside
    exact ne ((uniqueness b mb bc).trans (uniqueness c mc cc).symm)
  have bSize := blockBytes_pos b.order
  have cSize := blockBytes_pos c.order
  by_cases low : b.offset ≤ c.offset
  · apply Or.inl
    by_cases apart : b.offset + blockBytes b.order ≤ c.offset
    · exact apart
    · exact False.elim (different c.offset ⟨low, by omega⟩ ⟨Nat.le_refl _, by omega⟩)
  · apply Or.inr
    by_cases apart : c.offset + blockBytes c.order ≤ b.offset
    · exact apart
    · exact False.elim (different b.offset ⟨Nat.le_refl _, by omega⟩ ⟨by omega, by omega⟩)

theorem finalOrder_le {m : Bytes} {n : Nat} (h : Heap m n) {a : Block} (member : a ∈ h.blocks) :
    (coalesce h (h.top - a.order) a.offset a.order).order ≤ h.top := by
  have upper := (coalesce_orders h (h.top - a.order) a.offset a.order).2.1
  have lower := (h.headers a member).2.1
  omega

theorem push_reads_headers {mem : Bytes} {n : Nat} (h : Heap mem n) {a : Block}
    (allocated : a.free = false) (anchor : a ∈ h.blocks) (m : Bytes) :
    let r := coalesce h (h.top - a.order) a.offset a.order
    let ws := push h.start (h.freeList r.order) r.offset r.order
    readLE (applyWrites ws m) (h.start + r.offset) 4 = r.order ∧
      readLE (applyWrites ws m) (h.start + r.offset + 4) 4 = 1 := by
  intro r ws
  let p := h.start + r.offset
  let orderWord : Write := ⟨p, 4, r.order⟩
  let freeWord : Write := ⟨p + 4, 4, 1⟩
  let tail : List Write :=
    [⟨p + 8, 8, link (h.freeList r.order).head?⟩, ⟨p + 16, 8, noBlock⟩] ++
    ((h.freeList r.order).head?.toList.map fun next => ⟨h.start + next + 16, 8, r.offset⟩) ++
    [⟨Quic.HeapAlloc.headField r.order, 8, r.offset⟩]
  have seq : ws = orderWord :: freeWord :: tail := rfl
  have livePart := released_partition h anchor
  change Partition h.top (released r a h.blocks) at livePart
  have rootMem : Release.root r ∈ released r a h.blocks := List.mem_cons_self
  have rootDistinct : r.offset ∉ h.freeList r.order := by
    have noDup := releasedList_nodup h allocated anchor r.order
    change (releasedList r h.freeList r.order).Nodup at noDup
    simp [releasedList] at noDup
    exact noDup.1
  have small : r.order < 64 := Nat.lt_of_le_of_lt (finalOrder_le h anchor) h.maximum
  have headerFit := Quic.HeapAlloc.head_fits small
  have start := h.containsHeap.1
  have tailApart (w : Write) (hw : w ∈ tail) : WriteApart w p 8 := by
    unfold tail at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hw
    rcases hw with (((rfl | rfl) | ⟨next, inHead, rfl⟩) | rfl)
    · exact Or.inr (Nat.le_refl _)
    · exact Or.inr (by simp)
    · have member := List.mem_of_head? (Option.mem_toList.mp inHead)
      have different : next ≠ r.offset := by intro eq; subst next; exact rootDistinct member
      have inList : next ∈ releasedList r h.freeList r.order := by
        rw [releasedList, if_pos rfl]
        exact List.mem_cons_of_mem _ member
      have inPart := (lists_refine_partition h allocated r.order next).mp inList
      have separate := livePart.apart rootMem inPart (by
        change Release.root r ≠ (⟨next, r.order, true⟩ : Block)
        simpa [Release.root] using Ne.symm different)
      have size := block_min (livePart.aligned _ rootMem).1
      change 64 ≤ blockBytes r.order at size
      change r.offset + blockBytes r.order ≤ next ∨ next + blockBytes r.order ≤ r.offset at separate
      rcases separate with lo | hi
      · exact Or.inr (by unfold p; dsimp; omega)
      · exact Or.inl (by unfold p; dsimp; omega)
    · exact Or.inl (by unfold p; dsimp; omega)
  have apOrder : ∀ w ∈ freeWord :: tail, WriteApart w orderWord.offset orderWord.width := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | rest
    · exact Or.inr (Nat.le_refl _)
    · have h := tailApart w rest
      unfold WriteApart at *
      dsimp only [orderWord]
      omega
  have apFree : ∀ w ∈ tail, WriteApart w freeWord.offset freeWord.width := by
    intro w hw
    have h := tailApart w hw
    unfold WriteApart at *
    dsimp only [freeWord]
    omega
  rw [seq]
  have orderSeen := read_after_last [] (freeWord :: tail) m orderWord apOrder
  have freeSeen := read_after_last [orderWord] tail m freeWord apFree
  change readLE (applyWrites (orderWord :: freeWord :: tail) m) p 4 = r.order % 256 ^ 4 at orderSeen
  change readLE (applyWrites (orderWord :: freeWord :: tail) m) (p + 4) 4 = 1 % 256 ^ 4 at freeSeen
  rw [Nat.mod_eq_of_lt (show r.order < 256 ^ 4 by omega)] at orderSeen
  exact ⟨orderSeen, freeSeen⟩

theorem released_headers {m : Bytes} {n off : Nat} (h : Heap m n) {a : Block}
    (pick : allocatedBlock h off = some a) (b : Block) :
    let r := coalesce h (h.top - a.order) a.offset a.order
    b ∈ released r a h.blocks →
      readLE (after h off) (h.start + b.offset) 4 = b.order ∧
      readLE (after h off) (h.start + b.offset + 4) 4 = (if b.free then 1 else 0) := by
  intro r member
  obtain ⟨anchor, allocated, _⟩ := allocatedBlock_spec pick
  have parts := released_partition h anchor
  change Partition h.top (released r a h.blocks) at parts
  let root := Release.root r
  have rootMem : root ∈ released r a h.blocks := List.mem_cons_self
  rw [released_mem h.uniqueBlock] at member
  change b = root ∨ b ≠ a ∧ b ∈ h.blocks ∧ (∀ merge ∈ r.merges, b ≠ Merge.block merge) at member
  let front := (⟨heapUsedField, 8, readLE m heapUsedField 8 - blockBytes a.order⟩ : Write) ::
    (r.merges.flatMap fun merge => unlink h.start merge.order (h.freeList merge.order) merge.removed)
  let tail := push h.start (h.freeList r.order) r.offset r.order
  have eq : after h off = applyWrites tail (applyWrites front m) := by
    unfold after applyWrites
    rw [released_writes h pick]
    simp [front, tail, r, List.foldl_append]
  rw [eq]
  rcases member with rfl | ⟨notAnchor, old, notRemoved⟩
  · exact push_reads_headers h allocated anchor _
  · have stay : b ∈ released r a h.blocks :=
      (released_mem h.uniqueBlock r a b).mpr (Or.inr ⟨notAnchor, old, notRemoved⟩)
    have notRoot : b ≠ root := by
      intro eq
      have tailMem := (erase_merges_mem (List.Nodup.erase _ h.uniqueBlock) b).mpr
        ⟨(List.Nodup.mem_erase_iff h.uniqueBlock).mpr ⟨notAnchor, old⟩, notRemoved⟩
      rw [eq] at tailMem
      exact (List.nodup_cons.mp parts.nodup).1 tailMem
    have size := block_min (h.headers b old).1
    have rootSize := block_min (parts.aligned root rootMem).1
    have low := h.containsHeap.1
    have close : Quic.HeapAlloc.headField r.order + 8 ≤ fixedBytes :=
      Quic.HeapAlloc.head_fits (Nat.lt_of_le_of_lt (finalOrder_le h anchor) h.maximum)
    have fromPush (q : Nat) (fit : q + 4 ≤ 8) :
        readLE (applyWrites tail (applyWrites front m)) (h.start + b.offset + q) 4 =
        readLE (applyWrites front m) (h.start + b.offset + q) 4 := by
      apply read_unchanged
      intro w hw
      rcases push_location hw with ⟨addr, width⟩ | dst | ⟨p, pm, addr, width⟩
      · exact Or.inl (by rw [addr, width]; omega)
      · rcases parts.apart stay rootMem notRoot with left | right
        · exact Or.inr (by change b.offset + blockBytes b.order ≤ r.offset at left; omega)
        · exact Or.inl (by
            change r.offset + blockBytes r.order ≤ b.offset at right
            change 64 ≤ blockBytes r.order at rootSize
            omega)
      · let oldHead : Block := ⟨p, r.order, true⟩
        have oldMem : oldHead ∈ h.blocks := (h.listed r.order).2.2 p pm
        by_cases same : b = oldHead
        · exact Or.inr (by rw [addr]; have e : b.offset = p := congrArg Block.offset same; omega)
        · have oldSize : 64 ≤ blockBytes r.order := block_min (h.headers oldHead oldMem).1
          rcases blocks_apart h old oldMem same with left | right
          · exact Or.inr (by rw [addr]; change b.offset + blockBytes b.order ≤ p at left; omega)
          · exact Or.inl (by rw [addr, width]; change p + blockBytes r.order ≤ b.offset at right; omega)
    have fromFront (q : Nat) (fit : q + 4 ≤ 8) :
        readLE (applyWrites front m) (h.start + b.offset + q) 4 =
        readLE m (h.start + b.offset + q) 4 := by
      apply read_unchanged
      intro w hw
      simp only [front, List.mem_cons, List.mem_flatMap] at hw
      rcases hw with rfl | ⟨s, mem, affected⟩
      · exact Or.inl (by dsimp; unfold heapUsedField fixedBytes at *; omega)
      · have mh := (coalesce_orders h (h.top - a.order) a.offset a.order).2.2 s mem
        have hm : Merge.block s ∈ h.blocks := mh.2.2
        have ne : b.offset ≠ s.removed := by
          intro atSame
          have apart := blocks_apart h old hm (notRemoved s mem)
          have sb := blockBytes_pos s.order
          change b.offset + blockBytes b.order ≤ s.removed ∨
            s.removed + blockBytes s.order ≤ b.offset at apart
          omega
        have separate := unlink_header_apart h old hm ne affected
        unfold WriteApart at separate ⊢
        omega
    have preserved (q : Nat) (fit : q + 4 ≤ 8) :
        readLE (applyWrites tail (applyWrites front m)) (h.start + b.offset + q) 4 =
        readLE m (h.start + b.offset + q) 4 :=
      (fromPush q fit).trans (fromFront q fit)
    exact ⟨by simpa using (preserved 0 (by decide)).trans (h.headers b old).2.2.2.2.1,
      (preserved 4 (by decide)).trans (h.headers b old).2.2.2.2.2⟩

end Quic.StreamDropRx
