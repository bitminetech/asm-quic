import Requirements.QuicRecordSent
import Expected.QuicRecordAtContract
import Expected.QuicSpaceContract

namespace Quic.RecordSent

open Quic.Baseline

def lookupInput (x : Input) : RecordAt.Registered.Input :=
  ⟨.ofNat 64 x.ring, .ofNat 64 x.capacity, .ofNat 64 x.head, .ofNat 64 x.used⟩

namespace Valid

variable {x : Input} (h : Valid x)
include h

theorem recordRange : x.ring ≤ x.record ∧ x.record + 128 ≤ x.extent := by
  have fits := h.fits
  have pos := h.oldest
  have rem := Nat.mod_lt (x.head + x.used) (show 0 < x.capacity by omega)
  unfold Input.record
  omega

theorem recordAligned : x.record % 8 = 0 := by
  have := h.ringAligned
  unfold Input.record
  omega

theorem spaceRange : x.conn + 344 ≤ x.base ∧ x.base + 496 ≤ x.conn + 1832 ∧ x.base % 8 = 0 := by
  have := h.aligned
  unfold Input.base Input.selected
  split <;> try split
  all_goals simp only [Space.offset, Space.PacketNumberSpace.index]; omega

theorem lookupFields :
    (lookupInput x).ringBase.toNat = x.ring ∧ (lookupInput x).head.toNat = x.head ∧
    (lookupInput x).capacity.toNat = x.capacity ∧ (lookupInput x).index.toNat = x.used := by
  have := h.oldest
  have := h.capacity
  have := h.reserved
  have := h.fits
  have := h.extent
  simp only [lookupInput, BitVec.toNat_ofNat]
  refine ⟨Nat.mod_eq_of_lt ?_, Nat.mod_eq_of_lt ?_, Nat.mod_eq_of_lt ?_, Nat.mod_eq_of_lt ?_⟩
  all_goals omega

theorem layout : RecordAt.RingLayout (lookupInput x).ringBase (lookupInput x).head
    (lookupInput x).capacity (lookupInput x).index := by
  obtain ⟨r, hd, c, u⟩ := h.lookupFields
  have := h.fits
  have := h.extent
  constructor <;> simp only [r, hd, c, u]
  · exact h.capacity
  · exact h.oldest
  · exact h.reserved
  · exact h.ringAligned
  · omega

theorem slot : (lookupInput x).word = BitVec.ofNat 64 x.record := by
  obtain ⟨r, hd, c, u⟩ := h.lookupFields
  unfold RecordAt.Registered.Input.word RecordAt.offset
  simp only [UInt64.toNat_ofBitVec, UInt64.toBitVec_ofNat, r, hd, c, u]
  rfl

theorem packetSpace :
    Space.Registered.result (BitVec.ofNat 64 x.space) =
      BitVec.ofNat 64 (Space.offset x.selected) := by
  have := h.space
  have cases : x.space = 0 ∨ x.space = 1 ∨ x.space = 2 := by omega
  unfold Input.selected
  rcases cases with eq | eq | eq <;> rw [eq] <;> decide +kernel

theorem infoFits : x.info < 2^40 := by
  have := h.flags
  have := h.bytes
  have := h.space
  have := h.refs
  unfold Input.info
  omega

theorem fields :
    x.info % 65536 = x.size ∧ x.info / 65536 % 256 = x.space ∧
    x.info / 16777216 % 256 = x.flags + 1 ∧ x.info / 4294967296 = x.count := by
  have := h.flags
  have := h.bytes
  have := h.space
  unfold Input.info
  omega

end Valid

end Quic.RecordSent
