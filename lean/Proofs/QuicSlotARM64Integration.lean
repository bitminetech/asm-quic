import Expected.QuicSlotARM64Integration
import Proofs.QuicSlotARM64Run
import Proofs.QuicSlotArithmetic
import Proofs.QuicSlotCall
import Proofs.QuicRd8ARM64

namespace Quic.Slot.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract

private theorem candidateFits {s : State} {kind size}
    (layout : StateLayout s kind size) (valid : InRange s) :
    Fits ⟨s.readReg64 (.gpr 4), size⟩ ⟨.read, candidateAddr s, 4⟩ ∧
    Fits ⟨s.readReg64 (.gpr 4), size⟩ ⟨.read, candidateAddr s + 4, 4⟩ := by
  obtain ⟨_, _, address, _, extent, slotSize⟩ := candidate_address kind _ _ _ _ _ size layout valid
  change (candidateAddr s).toNat = (s.readReg64 (.gpr 4)).toNat + (slot s).toNat at address
  change (candidateAddr s).toNat + (readInput s 2).toNat ≤
    (s.readReg64 (.gpr 4)).toNat + size at extent
  have room : (candidateAddr s).toNat + 4 < 2^64 := by
    have limit := layout.stateExtent
    omega
  have updated : (candidateAddr s + 4).toNat = (candidateAddr s).toNat + 4 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt room
  simp only [Fits, updated]
  omega

private theorem candidateSite {s : State} {i : Nat} (site : i ∈ executionPath s)
    (which : i = 10 ∨ i = 13) : InRange s := by
  by_cases valid : InRange s
  · exact valid
  · rcases which with rfl | rfl <;> simp [executionPath, valid] at site

theorem data_regions : RegionsExpected := by
  intro base s kind size trace t admitted layout fetched
  obtain ⟨eq, _⟩ := (complete base s admitted).2 trace t fetched
  subst trace
  constructor
  · intro pc input output event address width seen
    obtain ⟨i, atSite, observation⟩ := List.mem_map.mp event
    have read := congrArg (fun x : Observation => x.2.1) observation
    rw [seen] at read
    have paths : i < 19 := by
      by_cases inside : InRange s <;> by_cases same : Current s <;> by_cases empty : Vacant s <;>
        simp [executionPath, inside, same, empty] at atSite <;> omega
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [expectedObservation] at read <;>
      rcases read with ⟨rfl, rfl⟩
    · exact Or.inl ⟨3, by decide, rfl, rfl⟩
    · exact Or.inl ⟨1, by decide, rfl, rfl⟩
    · exact Or.inl ⟨2, by decide, rfl, rfl⟩
    · exact Or.inl ⟨0, by decide, rfl, rfl⟩
    · have valid := candidateSite atSite (Or.inl rfl)
      exact Or.inr ⟨valid, rfl, (candidateFits layout valid).1⟩
    · have valid := candidateSite atSite (Or.inr rfl)
      exact Or.inr ⟨valid, rfl, (candidateFits layout valid).2⟩
  · intro pc input output event address width seen
    obtain ⟨i, _, observation⟩ := List.mem_map.mp event
    have write := congrArg (fun x : Observation => x.2.2) observation
    rw [seen] at write
    by_cases stored : i = 16
    · simpa [expectedObservation, stored] using write.symm
    · simp [expectedObservation, stored] at write

theorem byte_effects : BytesExpected := by
  intro base s trace t admitted fetched
  unfold ByteEffects
  rw [(complete base s admitted).2 trace t fetched |>.2.1]
  constructor
  · intro i hi
    have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Memory.write64, Memory.write8, Memory.read8, BitVec.extractLsb'] <;> rfl
  · intro address apart
    simp only [Memory.read8, Quic.Rd8.ARM64.stableCell _ _ _ _ apart]

private theorem word_roundtrip (m : Memory) (a x : Word) : (m.write64 a x).read64 a = x := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

theorem caller_continuation : CallerExpected := by
  intro p load s kind trace t _ link admitted fetched linked
  have effects := (complete load.actualEntry s admitted).2 trace t fetched |>.2
  have output : t.mem.read64 (s.readReg64 (.gpr 5)) = desired s := by
    rw [effects.1]
    exact word_roundtrip _ _ _
  obtain ⟨site, member, edgeKind, target, decoded, continued⟩ :=
    Registered.continued p load _ _ kind _ _ _ _ _ _ _ t.mem.read64 (desired s) linked output
  exact ⟨site, member, edgeKind, effects.2.2.1.trans link, target, decoded, continued⟩

end Quic.Slot.ARM64
