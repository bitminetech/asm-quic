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

end Quic.StreamRead
