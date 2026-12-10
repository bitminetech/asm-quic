import Expected.QuicVlenARM64Baseline
import Proofs.QuicVlenContract
import Proofs.QuicVlenARM64

namespace Quic.Vlen.ARM64

open Arm64 Quic.Put24.Contract Registered

private theorem write64_byte (m : Memory) (address value : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 address value).read8 (address + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.read8, Memory.write64, Memory.write8] <;> bv_omega

private theorem trace_eq (os : OS) (load : Load os.profile) (s : State) :
    retiredPCs (expectedTrace load.actualEntry s) =
      pcTrace os.profile ((registered os).publicKey load s) := by
  let v := (s.mem.read64 (s.readReg64 .x0)).toNat
  by_cases h1 : v < 64
  · cases os <;> dsimp only [v] at h1 <;>
      simp [retiredPCs, expectedTrace, fuel, h1, pcTrace, sites, registered, OS.profile, selectedWidth]
  · by_cases h2 : v < 16384
    · cases os <;> dsimp only [v] at h1 h2 <;>
        simp [retiredPCs, expectedTrace, fuel, h1, h2, pcTrace, sites, registered, OS.profile, selectedWidth]
    · by_cases h3 : v < 1073741824 <;> cases os <;> dsimp only [v] at h1 h2 h3 <;>
        simp [retiredPCs, expectedTrace, fuel, h1, h2, h3, pcTrace, sites, registered, OS.profile, selectedWidth]

private theorem baseline (os : OS) : Baseline.Equal (registered os).Requirements := by
  apply equal_from_fetched
  · intro load s entry
    obtain ⟨t, replay, effect⟩ := execution load.actualEntry s entry.core
    refine ⟨t, ⟨_, replay, (trace_eq os load s).symm⟩, ⟨effect.1, ?_⟩,
      ⟨effect.2.2.1.trans entry.link, effect.2.2.2⟩, congrArg some effect.2.1⟩
    intro i hi
    change some (t.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i)) = _
    rw [effect.1]
    exact congrArg some (write64_byte _ _ _ i hi)
  · intro load s left right a b first second
    obtain ⟨_, first, _⟩ := first
    obtain ⟨_, second, _⟩ := second
    exact congrArg Prod.fst (Option.some.inj (first.symm.trans second))
  · intro load s pcs t entry fetched
    obtain ⟨trace, fetched, rfl⟩ := fetched
    obtain ⟨_, replay, _⟩ := execution load.actualEntry s entry.core
    have same : trace = expectedTrace load.actualEntry s :=
      congrArg Prod.snd (Option.some.inj (fetched.symm.trans replay))
    rw [same]
    exact trace_eq os load s
  · intro _ _
    rfl
  · intro load s entry
    apply footprint_from_extent
    · cases os <;> exact entry.core.imageExtent
    · exact selected_cases _

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Vlen.ARM64
