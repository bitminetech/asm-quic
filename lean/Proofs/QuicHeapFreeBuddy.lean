import Proofs.QuicHeapFreeReference

namespace Quic.HeapFree

open Quic.HeapAlloc

structure AlignedBlock (offset order top : Nat) : Prop where
  aligned : blockBytes order ∣ offset
  fits : offset + blockBytes order ≤ blockBytes top
  orderBound : order ≤ top

theorem originalAligned {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {b : Block} (member : b ∈ heap.blocks) : AlignedBlock b.offset b.order heap.top := by
  obtain ⟨_, order, aligned, fits, _, _⟩ := heap.headers _ member
  exact ⟨Nat.dvd_of_mod_eq_zero aligned, fits, order⟩

theorem blockBytes_pos (order : Nat) : 0 < blockBytes order := Nat.two_pow_pos _

private theorem aligned_gap {unit left right : Nat} (l : unit ∣ left) (r : unit ∣ right)
    (lt : left < right) : left + unit ≤ right := by
  have gap := Nat.le_of_dvd (show 0 < right - left by omega) (Nat.dvd_sub r l)
  omega

theorem buddy_pair {offset order : Nat} (aligned : blockBytes order ∣ offset) :
    let parent := min offset (buddyOffset offset order)
    blockBytes (order + 1) ∣ parent ∧
    (offset = parent ∧ buddyOffset offset order = parent + blockBytes order ∨
     offset = parent + blockBytes order ∧ buddyOffset offset order = parent) := by
  let unit := blockBytes order
  let index := offset / unit
  let half := index / 2
  let parent := (unit * 2) * half
  have off : offset = unit * index := (Nat.mul_div_cancel' aligned).symm
  have indexEq : index = index % 2 + 2 * half := (Nat.mod_add_div index 2).symm
  change unit * 2 ∣ min offset (buddyOffset offset order) ∧ _
  have evenParent : unit * 2 ∣ parent := ⟨half, rfl⟩
  by_cases left : index % 2 = 0
  · have atLeft : offset = parent := by
      rw [off, indexEq, left, Nat.zero_add, ← Nat.mul_assoc]
    have atRight : buddyOffset offset order = parent + unit := by
      unfold buddyOffset
      change (if index % 2 = 0 then offset + unit else offset - unit) = _
      simp only [left, if_true, atLeft]
    have minimum : min offset (buddyOffset offset order) = parent := by
      calc
        min offset (buddyOffset offset order) = min parent (parent + unit) :=
          by rw [atRight, atLeft]
        _ = parent := Nat.min_eq_left (Nat.le_add_right _ _)
    rw [minimum]
    exact ⟨evenParent, Or.inl ⟨atLeft, atRight⟩⟩
  · have one : index % 2 = 1 := by omega
    have atRight : offset = parent + unit := by
      rw [off, indexEq, one, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      exact Nat.add_comm _ _
    have atLeft : buddyOffset offset order = parent := by
      unfold buddyOffset
      change (if index % 2 = 0 then offset + unit else offset - unit) = _
      simp only [left, if_false, atRight, Nat.add_sub_cancel]
    have minimum : min offset (buddyOffset offset order) = parent := by
      calc
        min offset (buddyOffset offset order) = min (parent + unit) parent :=
          by rw [atLeft, atRight]
        _ = parent := Nat.min_eq_right (Nat.le_add_right _ _)
    rw [minimum]
    exact ⟨evenParent, Or.inr ⟨atRight, atLeft⟩⟩

theorem buddy_aligned {offset order top : Nat} (h : AlignedBlock offset order top)
    (lower : order < top) :
    AlignedBlock (min offset (buddyOffset offset order)) (order + 1) top ∧
    AlignedBlock (buddyOffset offset order) order top := by
  let p := min offset (buddyOffset offset order)
  obtain ⟨align, halves⟩ := buddy_pair h.aligned
  change blockBytes (order + 1) ∣ p at align
  have increase : order + 1 ≤ top := by omega
  have div : blockBytes (order + 1) ∣ blockBytes top :=
    Nat.pow_dvd_pow 2 increase
  have pLe : p ≤ offset := Nat.min_le_left _ _
  have pLt : p < blockBytes top := by
    have fits := h.fits
    have pos := blockBytes_pos order
    omega
  have parentFits := aligned_gap align div pLt
  have divOld : blockBytes order ∣ blockBytes (order + 1) :=
    Nat.pow_dvd_pow 2 (Nat.le_succ order)
  have pa := Nat.dvd_trans divOld align
  have both : buddyOffset offset order = p ∨ buddyOffset offset order = p + blockBytes order :=
    halves.elim (Or.inr ∘ And.right) (Or.inl ∘ And.right)
  refine ⟨⟨align, parentFits, increase⟩, ⟨?_, ?_, h.orderBound⟩⟩
  · rcases both with eq | eq <;> rw [eq]
    · exact pa
    · exact Nat.dvd_add pa (Nat.dvd_refl _)
  · rw [block_double, Nat.mul_two] at parentFits
    rcases both with eq | eq <;> rw [eq] <;> omega

theorem covers_survives_merge {offset order anchor : Nat}
    (aligned : blockBytes order ∣ offset)
    (covers : offset ≤ anchor ∧ anchor < offset + blockBytes order) :
    let p := min offset (buddyOffset offset order)
    p ≤ anchor ∧ anchor < p + blockBytes (order + 1) := by
  obtain ⟨_, halves⟩ := buddy_pair aligned
  let p := min offset (buddyOffset offset order)
  change p ≤ anchor ∧ anchor < p + blockBytes (order + 1)
  rw [block_double, Nat.mul_two]
  change (offset = p ∧ _ ∨ offset = p + blockBytes order ∧ _) at halves
  rcases halves with ⟨eq, _⟩ | ⟨eq, _⟩ <;> omega

theorem buddy_is_header {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {anchor : Block} (inHeap : anchor ∈ heap.blocks)
    {offset order : Nat} (h : AlignedBlock offset order heap.top)
    (lower : order < heap.top) (anchorOrder : anchor.order ≤ order)
    (window : offset ≤ anchor.offset ∧ anchor.offset < offset + blockBytes order) :
    ∃ b ∈ heap.blocks, b.offset = buddyOffset offset order ∧ b.order ≤ order := by
  let buddy := buddyOffset offset order
  let parent := min offset buddy
  obtain ⟨hp, hb⟩ := buddy_aligned h lower
  have within : buddy < blockBytes heap.top := by
    have fits := hb.fits
    have pos := blockBytes_pos order
    omega
  obtain ⟨b, member, covers, unique⟩ := heap.complete buddy within
  have bAligned := (originalAligned heap member).aligned
  have bEndAligned := Nat.dvd_add bAligned (Nat.dvd_refl (blockBytes b.order))
  have small : b.order ≤ order := by
    by_cases large : b.order ≤ order
    · exact large
    exfalso
    have multiple : blockBytes (order + 1) ∣ blockBytes b.order :=
      Nat.pow_dvd_pow 2 (by omega)
    have left := Nat.dvd_trans multiple bAligned
    have right := Nat.dvd_trans multiple bEndAligned
    have byParent : parent ≤ buddy ∧ buddy < parent + blockBytes (order + 1) := by
      obtain ⟨_, halves⟩ := buddy_pair h.aligned
      change (offset = parent ∧ buddy = parent + blockBytes order ∨
        offset = parent + blockBytes order ∧ buddy = parent) at halves
      have positive := blockBytes_pos order
      rw [block_double, Nat.mul_two]
      rcases halves with ⟨_, eq⟩ | ⟨_, eq⟩ <;> omega
    have coversLeft : b.offset ≤ parent := by
      by_cases tooLeft : b.offset ≤ parent
      · exact tooLeft
      exfalso
      have gap := aligned_gap hp.aligned left (show parent < b.offset by omega)
      exact (Nat.not_le_of_gt byParent.2) (Nat.le_trans gap covers.1)
    have coversRight : parent + blockBytes (order + 1) ≤ b.offset + blockBytes b.order :=
      aligned_gap hp.aligned right (Nat.lt_of_le_of_lt byParent.1 covers.2)
    have ac := covers_survives_merge h.aligned window
    have ac' : b.covers anchor.offset :=
      ⟨Nat.le_trans coversLeft ac.1, Nat.lt_of_lt_of_le ac.2 coversRight⟩
    have anchorSelf : anchor.covers anchor.offset :=
      ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (blockBytes_pos _)⟩
    have anchorFits := (originalAligned heap inHeap).fits
    have anchorInside : anchor.offset < blockBytes heap.top := by
      have pos := blockBytes_pos anchor.order
      omega
    obtain ⟨c, _, _, uniqueAnchor⟩ := heap.complete anchor.offset anchorInside
    have eq : b = anchor := (uniqueAnchor b member ac').trans
      (uniqueAnchor anchor inHeap anchorSelf).symm
    exact large (eq.symm ▸ anchorOrder)
  have div : blockBytes b.order ∣ blockBytes order := Nat.pow_dvd_pow 2 small
  have buddyAligned := Nat.dvd_trans div hb.aligned
  have atStart : b.offset = buddy := by
    by_cases different : b.offset = buddy
    · exact different
    exfalso
    have gap := aligned_gap bAligned buddyAligned
      (Nat.lt_of_le_of_ne covers.1 different)
    exact (Nat.not_le_of_gt covers.2) gap
  exact ⟨b, member, atStart, small⟩


private theorem xor_low (n : Nat) :
    n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  have high : (n ^^^ 1) / 2 = n / 2 := by
    have eq := Nat.xor_div_two_pow (a := n) (b := 1) (n := 1)
    simpa using eq
  have left := Nat.mod_add_div n 2
  have right := Nat.mod_add_div (n ^^^ 1) 2
  rw [high] at right
  have low := Nat.xor_mod_two_eq_one (a := n) (b := 1)
  simp only [Nat.reduceMod, eq_self, iff_true] at low
  by_cases even : n % 2 = 0
  · have last : (n ^^^ 1) % 2 = 1 := low.mpr (by omega)
    simp only [if_pos even]
    omega
  · have last : (n ^^^ 1) % 2 ≠ 1 := fun h => low.mp h (by omega)
    simp only [if_neg even]
    omega

theorem buddy_eq_xor {offset order : Nat} (aligned : blockBytes order ∣ offset) :
    buddyOffset offset order = offset ^^^ blockBytes order := by
  have modZero : offset % 2 ^ order = 0 := Nat.mod_eq_zero_of_dvd aligned
  have low : (offset ^^^ 2 ^ order) % 2 ^ order = 0 := by
    rw [Nat.xor_mod_two_pow, modZero, Nat.mod_self, Nat.xor_zero]
  have high : (offset ^^^ 2 ^ order) / 2 ^ order = offset / 2 ^ order ^^^ 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos _)]
  have reconstruct := Nat.mod_add_div (offset ^^^ 2 ^ order) (2 ^ order)
  have off := Nat.mul_div_cancel' aligned
  change 2 ^ order * (offset / 2 ^ order) = offset at off
  rw [low, high, Nat.zero_add, xor_low] at reconstruct
  unfold buddyOffset blockBytes
  split
  · rename_i even
    rw [if_pos even, Nat.mul_add, Nat.mul_one, off] at reconstruct
    exact reconstruct
  · rename_i odd
    rw [if_neg odd, Nat.mul_sub, Nat.mul_one, off] at reconstruct
    exact reconstruct

theorem buddy_predicate {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {anchor : Block} (inHeap : anchor ∈ heap.blocks)
    {offset order : Nat} (h : AlignedBlock offset order heap.top)
    (lower : order < heap.top) (anchorOrder : anchor.order ≤ order)
    (window : offset ≤ anchor.offset ∧ anchor.offset < offset + blockBytes order) :
    let b := buddyOffset offset order
    ⟨b, order, true⟩ ∈ heap.blocks ↔
      readLE mem (heap.start + b + 4) 4 = 1 ∧ readLE mem (heap.start + b) 4 = order := by
  dsimp only
  constructor
  · intro h
    exact ⟨(heap.headers _ h).2.2.2.2.2, (heap.headers _ h).2.2.2.2.1⟩
  · rintro ⟨flag, ord⟩
    obtain ⟨b, member, eq, _⟩ := buddy_is_header heap inHeap h lower anchorOrder window
    have ⟨memOrder, memFlag⟩ := (heap.headers _ member).2.2.2.2
    rw [← eq, memFlag] at flag
    rw [← eq, memOrder] at ord
    have free : b.free = true := by cases h : b.free <;> simp_all
    obtain ⟨bo, k, f⟩ := b
    simp only at eq ord free
    simpa [eq, ord, free] using member

end Quic.HeapFree
