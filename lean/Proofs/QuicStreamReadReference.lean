import Reference.QuicStreamRead

namespace Quic.StreamRead

theorem slices_sound (extent : Nat) (md : Nat → Chunk) (link remaining : Nat)
    (parts : List Slice) (ok : slices extent md link remaining = some parts) :
    (parts.map Slice.length).sum = remaining ∧
      ∀ p ∈ parts, 0 < p.length ∧ p.start + p.length ≤ extent := by
  induction remaining using Nat.strongRecOn generalizing link parts with
  | ind budget ih =>
    rw [slices] at ok
    by_cases last : link = 0
    · by_cases empty : budget = 0
      · simp [last, empty] at ok
        simp [ok, empty]
      · simp [last, empty] at ok
    · by_cases hdr : headerFits extent link
      · by_cases fits : chunkFits extent link budget (md link)
        · simp only [last, if_false, if_pos hdr, dif_pos fits] at ok
          have smaller : budget - (md link).length < budget := by
            have := fits.1
            have := fits.2.1
            omega
          cases rest : slices extent md (md link).next (budget - (md link).length) with
          | none => simp [rest] at ok
          | some tail =>
            have sound := ih _ smaller _ _ rest
            simp [rest] at ok
            rw [← ok]
            constructor
            · simp [sound.1]
              have := fits.2.1
              omega
            · intro p mem
              simp only [List.mem_cons] at mem
              rcases mem with rfl | mem
              · exact ⟨fits.1, fits.2.2⟩
              · exact sound.2 _ mem
        · simp [last, hdr, fits] at ok
      · simp [last, hdr] at ok

def contents (parts : List Slice) (payload : Nat → UInt8) : List UInt8 :=
  parts.flatMap fun p => (List.range p.length).map (fun i => payload (p.start + i))

theorem contents_length (parts : List Slice) (payload : Nat → UInt8) :
    (contents parts payload).length = (parts.map Slice.length).sum := by
  induction parts with
  | nil => rfl
  | cons p tail ih => simp [contents]

theorem copied_length (r : Request) (q : Queue) (md : Nat → Chunk) (payload : Nat → UInt8)
    (result : reference r q md payload = .copied bytes) : bytes.length = r.count := by
  unfold reference at result
  split at result
  · contradiction
  split at result
  · rename_i zero
    cases result
    exact zero.symm
  split at result
  · contradiction
  rename_i admitted
  split at result
  · contradiction
  rename_i parts shape
  cases result
  have sound := (slices_sound _ _ _ _ _ shape).1
  have extent := contents_length parts payload
  simp only [List.length_take, List.length_drop]
  rw [show ((parts.flatMap fun s =>
      (List.range s.length).map fun i => payload (s.start + i))).length = q.written - q.base
        from extent.trans sound]
  exact Nat.min_eq_left (by omega)

theorem capacity_gate (r : Request) (q : Queue) (md : Nat → Chunk) (payload : Nat → UInt8) :
    reference r q md payload = .bufferTooSmall ↔ ¬ destinationFits r := by
  unfold reference destinationFits
  by_cases short : r.destinationStart + r.count > r.destinationExtent
  · simp [short, Nat.not_le.mpr short]
  · simp only [short, if_false]
    constructor
    · intro outcome
      split at outcome
      · contradiction
      split at outcome
      · contradiction
      split at outcome <;> contradiction
    · omega

theorem zero_copy (r : Request) (q : Queue) (md : Nat → Chunk) (payload : Nat → UInt8)
    (fits : destinationFits r) (empty : r.count = 0) :
    reference r q md payload = .copied [] := by
  have start : r.destinationStart ≤ r.destinationExtent := by
    unfold destinationFits at fits
    omega
  simp [reference, empty, start]

theorem copied_frame_valid (r : Request) (q : Queue) (md : Nat → Chunk) (payload : Nat → UInt8)
    (nonempty : 0 < r.count) (id off : EthLib.Networking.Quic.Varint)
    (offset : r.offset = off.val) (lp fin : Bool) (bytes : List UInt8)
    (ok : reference r q md payload = .copied bytes) :
    (EthLib.Networking.Quic.Frame.Frame.stream id (some off) lp fin bytes.toByteArray).Valid := by
  have len := copied_length r q md payload ok
  unfold reference at ok
  split at ok
  · contradiction
  split at ok
  · omega
  split at ok
  · contradiction
  rename_i admitted
  rw [ethlibStreamSpan]
  simp only [List.size_toByteArray, len]
  unfold streamLimit at admitted ⊢
  omega

end Quic.StreamRead
