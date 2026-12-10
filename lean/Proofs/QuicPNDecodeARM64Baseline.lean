import Expected.QuicPNDecodeARM64Baseline
import Proofs.QuicPNDecodeContract
import Proofs.QuicPNDecodeARM64Fixed

namespace Quic.PNDecode.ARM64Fixed

open Arm64 Quic.Put24.Contract Registered

private theorem fetched_unique {prog : Program} {s a b : State} {es fs : List Event}
    (first : Fetched prog s es a) (second : Fetched prog s fs b)
    (same : es.length = fs.length) : es = fs ∧ a = b := by
  induction first generalizing b fs with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next => simp at same
  | next _ decoded _ ih =>
    cases second with
    | done => simp at same
    | next _ other tail =>
      cases Option.some.inj (decoded.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih tail (Nat.succ.inj same)
      exact ⟨rfl, rfl⟩

private theorem write_bytes (m : Memory) (a v : Word64) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = (v >>> (8 * i)).setWidth 8 := by
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.read8, Memory.write64, Memory.write8] <;> bv_omega

private theorem baseline (os : OS) : Baseline.Equal (registered os).Requirements := by
  apply equal_from_fetched
  · intro load s entry
    obtain ⟨t, steps, ram, ret, sp, live, status, regs, controls⟩ := equal.1 _ _ entry.core
    have schedule : fixedTrace load.actualEntry s = Registered.trace os.profile ((registered os).publicKey load s) := by
      cases os <;> rfl
    have stored : t.mem = (registered os).store s ((registered os).input s).word := ram
    refine ⟨t, ⟨schedule ▸ steps, ?_⟩, ⟨stored, ?_, ?_⟩,
      ⟨ret.trans entry.link, sp, live, regs, controls⟩, congrArg some status⟩
    · cases os <;> rfl
    · intro a outside
      change t.mem.read8 a = s.mem.read8 a
      rw [stored]
      simp only [Memory.read8, registered, stableCell _ _ _ _ outside]
    · intro i hi
      change some (t.mem.read8 (ptr s 3 + BitVec.ofNat 64 i)) =
        some ((((registered os).input s).word >>> (8 * i)).setWidth 8)
      rw [stored]
      exact congrArg some (write_bytes _ _ _ i hi)
  · intro load s left right a b first second
    exact fetched_unique first.1 second.1 (first.2.trans second.2.symm)
  · intro load s entry
    apply Registered.footprint_from_extent
    cases os <;> exact entry.core.codeExtent

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.PNDecode.ARM64Fixed
