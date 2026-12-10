import Expected.QuicStreamResetAckedARM64Baseline
import Proofs.QuicStreamResetAckedContract
import Proofs.QuicStreamResetAckedARM64

namespace Quic.StreamResetAcked.ARM64

open Arm64 Quic.Put24.Contract Registered

private theorem step_unique {base : BitVec 64} {s a b : State}
    (first : Step (program base) s a) (second : Step (program base) s b) : a = b := by
  have unhooked : (program base).externAt? s.pc = none := rfl
  cases first <;> cases second <;> simp_all

private theorem counted_unique {base : BitVec 64} {n : Nat} {s a b : State}
    (first : CountedSteps (program base) n s a) (second : CountedSteps (program base) n s b) : a = b := by
  induction first generalizing b with
  | zero => cases second; rfl
  | next one _ ih =>
    cases second with
    | next other rest =>
      cases step_unique one other
      exact ih rest

private theorem modeled_eq (os : OS) {load : Load os.profile} {s : State}
    (entry : LoadedEntry os load s) :
    modeledTrace load.actualEntry s = Registered.trace os.profile ((registered os).publicKey load s) := by
  rw [modeledTrace_fixed _ _ entry.core]
  cases os <;>
    simp [registered, OS.profile, Registered.trace, retireSites, Profile.stack, expectedTrace]

private theorem write64_byte (m : Memory) (address value : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 address value).read8 (address + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.read8, Memory.write64, Memory.write8] <;> bv_omega

private theorem baseline (os : OS) : Baseline.Equal (registered os).Requirements := by
  apply equal_from_fetched
  · intro load s entry
    have ram := (exactEffect load.actualEntry s entry.core).1
    have returned := callGuarantee load.actualEntry s entry.core
    refine ⟨executeDecoded load.actualEntry s, ⟨fetchedSteps _ _ entry.core, (modeled_eq os entry).symm⟩,
      ⟨ram, (accessAndFrame _ _ entry.core).2, ?_⟩, ⟨returned.2.1.trans entry.link, returned.2.2⟩, congrArg some returned.1⟩
    intro i hi
    change some ((executeDecoded load.actualEntry s).mem.read8 (s.readReg64 (.gpr 0) + BitVec.ofNat 64 i)) =
      some ((referenceValue s >>> (8 * i)).setWidth 8)
    rw [ram]
    exact congrArg some (write64_byte _ _ _ i hi)
  · intro load s left right a b first second
    exact counted_unique first.1 second.1
  · intro load s es t entry fetched
    exact fetched.2.trans (modeled_eq os entry)
  · intro load s entry
    apply Registered.footprint_from_extents
    · cases os <;> exact entry.core.codeExtent
    · exact entry.core.flagsExtent
    · cases os <;> intro h <;> contradiction

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.StreamResetAcked.ARM64
