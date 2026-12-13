import Proofs.QuicStreamReadARM64Entry

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract

theorem limitCheck (value : Word) : value >>> 62 = 0#64 ↔ value.toNat < streamLimit := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change value.toNat / 2^62 = 0 ↔ value.toNat < streamLimit
  simp [Nat.div_eq_zero_iff, streamLimit]

theorem queueArithmetic (s : CPU)
    (offset : inputOffset s ≤ queueEnd s) (start : queueStart s ≤ inputOffset s) :
    (queued s).toNat = (queueEnd s).toNat - (queueStart s).toNat := by
  have avail : (available s).toNat = (queueEnd s).toNat - (inputOffset s).toNat :=
    BitVec.toNat_sub_of_le offset
  have skip : (skipBytes s).toNat = (inputOffset s).toNat - (queueStart s).toNat :=
    BitVec.toNat_sub_of_le start
  change (inputOffset s).toNat ≤ (queueEnd s).toNat at offset
  change (queueStart s).toNat ≤ (inputOffset s).toNat at start
  have bound := (queueEnd s).isLt
  unfold queued
  rw [BitVec.toNat_add_of_lt (by omega), avail, skip]
  omega

theorem setupMatchesQueue (s : CPU) (q : Queue) (r : Request)
    (written : q.written = (queueEnd s).toNat) (start : q.base = (queueStart s).toNat)
    (offset : r.offset = (inputOffset s).toNat) (count : r.count = (reg s 6).toNat)
    (extent : r.arenaExtent = (outerExtent s).toNat) :
    SetupChecks s ↔ queueFits r q ∧ 16 ≤ r.arenaExtent := by
  constructor
  · intro h
    rcases h with ⟨top, availableOffset, requestedCount, stale, arena, minArena⟩
    have availableCount : (available s).toNat = (queueEnd s).toNat - (inputOffset s).toNat :=
      BitVec.toNat_sub_of_le availableOffset
    have queuedCount := queueArithmetic s availableOffset stale
    change (reg s 6).toNat ≤ (available s).toNat at requestedCount
    change (queued s).toNat ≤ (outerExtent s).toNat at arena
    change (queueStart s).toNat ≤ (inputOffset s).toNat at stale
    change (inputOffset s).toNat ≤ (queueEnd s).toNat at availableOffset
    refine ⟨⟨by omega, by omega, written ▸ (limitCheck _).mp top, by omega⟩, ?_⟩
    exact extent ▸ minArena
  · rintro ⟨⟨old, endpoint, limit, budget⟩, minArena⟩
    have allowed : inputOffset s ≤ queueEnd s := by
      change (inputOffset s).toNat ≤ (queueEnd s).toNat
      omega
    have fresh : queueStart s ≤ inputOffset s := by
      change (queueStart s).toNat ≤ (inputOffset s).toNat
      omega
    have availableCount : (available s).toNat = (queueEnd s).toNat - (inputOffset s).toNat :=
      BitVec.toNat_sub_of_le allowed
    have queuedCount := queueArithmetic s allowed fresh
    refine ⟨(limitCheck _).mpr (written ▸ limit), allowed, ?_, fresh, ?_, ?_⟩
    · change (reg s 6).toNat ≤ (available s).toNat
      omega
    · change (queued s).toNat ≤ (outerExtent s).toNat
      omega
    · change 16 ≤ (outerExtent s).toNat
      exact extent ▸ minArena

theorem maskCheck (link : Word) : link &&& 7#64 = 0#64 ↔ link.toNat % 8 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  exact Iff.of_eq (congrArg (· = 0) (Nat.and_two_pow_sub_one_eq_mod link.toNat 3))

theorem headerCheck (arena bound link : Word) (extent : arena.toNat = bound.toNat + 16) :
    headerFits arena.toNat link.toNat ↔ link ≠ 0#64 ∧ link &&& 7#64 = 0#64 ∧ link ≤ bound := by
  rw [maskCheck]
  change (0 < link.toNat ∧ link.toNat % 8 = 0 ∧ link.toNat + 16 ≤ arena.toNat) ↔ _
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.le_def]
  change _ ↔ link.toNat ≠ 0 ∧ _
  omega

theorem lengthCheck (arena bound link remaining len : Word)
    (extent : arena.toNat = bound.toNat + 16) (fits : link ≤ bound) (next : Nat) :
    chunkFits arena.toNat link.toNat remaining.toNat ⟨next, len.toNat⟩ ↔
    len ≠ 0#64 ∧ len ≤ bound - link ∧ len ≤ remaining := by
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.le_def, BitVec.toNat_sub_of_le fits]
  change (0 < len.toNat ∧ len.toNat ≤ remaining.toNat ∧ link.toNat + 16 + len.toNat ≤ arena.toNat) ↔
    len.toNat ≠ 0 ∧ len.toNat ≤ bound.toNat - link.toNat ∧ len.toNat ≤ remaining.toNat
  change link.toNat ≤ bound.toNat at fits
  omega

end Quic.StreamRead.ARM64
