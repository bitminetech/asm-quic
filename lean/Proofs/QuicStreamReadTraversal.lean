import Expected.QuicStreamReadContract
import Proofs.QuicStreamReadReference

namespace Quic.StreamRead

/-- Physical source byte positions in the order they are copied. A failed
    traversal may have copied a provisional prefix before its failure. -/
structure Traversal where
  valid : Bool
  sourceOffsets : List Nat
  deriving DecidableEq

def traverse (extent : Nat) (md : Nat → Chunk)
    (link remaining skip count : Nat) : Traversal :=
  if link = 0 then ⟨remaining == 0, []⟩
  else if headerFits extent link then
    let c := md link
    if h : chunkFits extent link remaining c then
      let copies := min count (c.length - skip)
      let start := link + chunkHeaderSize + skip
      let rest := traverse extent md c.next (remaining - c.length) (skip - c.length) (count - copies)
      ⟨rest.valid, List.range' start copies ++ rest.sourceOffsets⟩
    else ⟨false, []⟩
  else ⟨false, []⟩
termination_by remaining
decreasing_by
  change remaining - c.length < remaining
  have := h.1
  have := h.2.1
  omega

def sourceOffsets (parts : List Slice) : List Nat :=
  parts.flatMap fun p => List.range' p.start p.length

theorem traversal_validity (extent : Nat) (md : Nat → Chunk)
    (link remaining skip count : Nat) :
    (traverse extent md link remaining skip count).valid =
      (slices extent md link remaining).isSome := by
  induction remaining using Nat.strongRecOn generalizing link skip count with
  | ind remaining ih =>
    rw [traverse, slices]
    by_cases last : link = 0
    · by_cases empty : remaining = 0 <;> simp [last, empty]
    · by_cases hdr : headerFits extent link
      · by_cases fits : chunkFits extent link remaining (md link)
        · simp only [last, if_false, if_pos hdr, dif_pos fits]
          rw [ih]
          · cases slices extent md (md link).next (remaining - (md link).length) <;> rfl
          · have := fits.1
            have := fits.2.1
            omega
        · simp [last, hdr, fits]
      · simp [last, hdr]

theorem traversal_read_bound (extent : Nat) (md : Nat → Chunk)
    (link remaining skip count : Nat) :
    ∀ i ∈ (traverse extent md link remaining skip count).sourceOffsets, i < extent := by
  induction remaining using Nat.strongRecOn generalizing link skip count with
  | ind remaining ih =>
    rw [traverse]
    by_cases last : link = 0
    · simp [last]
    · by_cases hdr : headerFits extent link
      · by_cases fits : chunkFits extent link remaining (md link)
        · have smaller : remaining - (md link).length < remaining := by
            have := fits.1
            have := fits.2.1
            omega
          simp only [last, if_false, if_pos hdr, dif_pos fits, List.mem_append, List.mem_range']
          intro i h
          rcases h with here | rest
          · have := fits.2.2
            omega
          · exact ih _ smaller _ _ _ _ rest
        · simp [last, hdr, fits]
      · simp [last, hdr]

theorem traversal_write_bound (extent : Nat) (md : Nat → Chunk)
    (link remaining skip count : Nat) :
    (traverse extent md link remaining skip count).sourceOffsets.length ≤ count := by
  induction remaining using Nat.strongRecOn generalizing link skip count with
  | ind remaining ih =>
    rw [traverse]
    by_cases last : link = 0
    · simp [last]
    · by_cases hdr : headerFits extent link
      · by_cases fits : chunkFits extent link remaining (md link)
        · have smaller : remaining - (md link).length < remaining := by
            have := fits.1
            have := fits.2.1
            omega
          simp only [last, if_false, if_pos hdr, dif_pos fits, List.length_append, List.length_range']
          have tail := ih _ smaller (md link).next (skip - (md link).length)
            (count - min count ((md link).length - skip))
          omega
        · simp [last, hdr, fits]
      · simp [last, hdr]

theorem traversal_success (extent : Nat) (md : Nat → Chunk)
    (link remaining skip count : Nat) {parts : List Slice}
    (valid : slices extent md link remaining = some parts) :
    (traverse extent md link remaining skip count).sourceOffsets =
      ((sourceOffsets parts).drop skip).take count := by
  induction remaining using Nat.strongRecOn generalizing link skip count parts with
  | ind remaining ih =>
    rw [traverse, slices] at *
    by_cases last : link = 0
    · by_cases empty : remaining = 0
      · simp [last, empty] at valid
        simp [last, valid, sourceOffsets]
      · simp [last, empty] at valid
    · by_cases hdr : headerFits extent link
      · by_cases fits : chunkFits extent link remaining (md link)
        · simp only [last, if_false, if_pos hdr, dif_pos fits] at valid ⊢
          have smaller : remaining - (md link).length < remaining := by
            have := fits.1
            have := fits.2.1
            omega
          cases tail : slices extent md (md link).next (remaining - (md link).length) with
          | none => simp [tail] at valid
          | some rest =>
            simp [tail] at valid
            rw [← valid, ih _ smaller _ _ _ tail]
            simp only [sourceOffsets, List.flatMap_cons, List.drop_append, List.length_range',
              List.drop_range', List.take_append, Nat.add_assoc, Nat.mul_one]
            by_cases short : count ≤ (md link).length - skip
            · rw [Nat.min_eq_left short, List.take_range'_of_length_ge short]
              rw [show count - count = count - ((md link).length - skip) by omega]
            · have full : (md link).length - skip ≤ count := by omega
              rw [Nat.min_eq_right full, List.take_range'_of_length_le full]
        · simp [last, hdr, fits] at valid
      · simp [last, hdr] at valid

theorem sourceOffsets_contents (parts : List Slice) (payload : Nat → UInt8) :
    (sourceOffsets parts).map payload = contents parts payload := by
  induction parts with
  | nil => rfl
  | cons p rest ih =>
    unfold sourceOffsets contents at *
    simp only [List.flatMap_cons, List.map_append, ih]
    have rangeShift : List.range' p.start p.length = (List.range p.length).map (p.start + ·) := by
      rw [List.range_eq_range', List.map_add_range']
      simp
    rw [rangeShift, List.map_map]
    rfl

theorem reference_from_traversal (r : Request) (q : Queue) (md : Nat → Chunk)
    (payload : Nat → UInt8) (space : destinationFits r) (someBytes : 0 < r.count)
    (fits : queueFits r q) :
    let walk := traverse r.arenaExtent md q.head (q.written - q.base) (r.offset - q.base) r.count
    reference r q md payload =
      if walk.valid then .copied (walk.sourceOffsets.map payload) else .invalidArgument := by
  have outside : ¬ (q.base > r.offset ∨ r.offset + r.count > q.written ∨
      q.written ≥ streamLimit ∨ q.written - q.base > r.arenaExtent) := by
    unfold queueFits at fits
    omega
  let walk := traverse r.arenaExtent md q.head (q.written - q.base) (r.offset - q.base) r.count
  change reference r q md payload =
    if walk.valid then .copied (walk.sourceOffsets.map payload) else .invalidArgument
  have enough : ¬ r.destinationStart + r.count > r.destinationExtent := Nat.not_lt.mpr space
  have positive : r.count ≠ 0 := Nat.ne_of_gt someBytes
  unfold reference
  simp only [enough, if_false, positive, outside]
  have yes := traversal_validity r.arenaExtent md q.head (q.written - q.base) (r.offset - q.base) r.count
  change walk.valid = _ at yes
  cases result : slices r.arenaExtent md q.head (q.written - q.base) with
  | none =>
    rw [result] at yes
    rw [yes]
    rfl
  | some parts =>
    rw [result] at yes
    rw [yes]
    have offsets := traversal_success r.arenaExtent md q.head (q.written - q.base)
      (r.offset - q.base) r.count result
    change _ = Result.copied (walk.sourceOffsets.map payload)
    change walk.sourceOffsets = _ at offsets
    rw [offsets, List.map_take, List.map_drop, sourceOffsets_contents]
    rfl

end Quic.StreamRead
