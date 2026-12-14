import Proofs.QuicCrxCompactX86Outside
import Proofs.QuicCrxCompactMemoryAlgebra

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline Quic.Reference.CrxCompact
open Quic.CrxCompact.MemoryAlgebra

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem intermediateOutsideHeader {os : OS} {k : Public} (g : Geometry os.profile (linkedImage os.profile) k)
    (m : Bytes) (origin take : Word) (len : Nat) (lim : len ≤ capacity)
    (i : Nat) (hi : countOffset ≤ i) (hi' : i < spaceSize) :
    compactIntermediate k m origin take len (offset k.space i) = m (offset k.space i) := by
  have inside : (spaceLoan k).Contains (offset k.space i) :=
    fitContains (offsetFits (spaceLoan k) g.spaceValid i 1 (by change i+1 ≤ spaceSize; omega) (by decide) .read)
  have apart : ¬ (blockLoan k).Contains (offset k.space i) :=
    fun block => g.separation _ inside block
  unfold compactIntermediate
  rw [payloadOutside g.blockValid _ _ _ _ lim apart]
  unfold headerView
  rw [encodeWordUnchanged, encodeWordUnchanged]
  all_goals
    intro j hj
    rw [offsetAdd]
    apply splitSpaceOffsets g.spaceValid <;>
      simp only [takenOffset, baseOffset, countOffset, spaceSize] at * <;> omega

theorem middleSlot {os : OS} {k : Public} (g : Geometry os.profile (linkedImage os.profile) k)
    (m : Bytes) (origin take : Word) (len : Nat) (lim : len ≤ capacity)
    (i d : Nat) (hi : i < 4) (hd : d = 0 ∨ d = 8) :
    word (compactIntermediate k m origin take len) (offset (slotAt k.space i) d) =
      word m (offset (slotAt k.space i) d) := by
  apply wordCongr
  intro j hj
  rw [slotAt, offsetAdd, offsetAdd]
  apply intermediateOutsideHeader (os := os) g _ _ _ _ lim <;>
    simp only [rangesOffset, countOffset, spaceSize] <;> rcases hd with h | h <;> omega

theorem middleCount {os : OS} {k : Public} (g : Geometry os.profile (linkedImage os.profile) k)
    (m : Bytes) (origin take : Word) (len : Nat) (lim : len ≤ capacity) :
    word (compactIntermediate k m origin take len) (offset k.space countOffset) =
      word m (offset k.space countOffset) := by
  apply wordCongr
  intro j hj
  rw [offsetAdd]
  exact intermediateOutsideHeader (os := os) g _ _ _ _ lim _ (by omega)
    (by unfold countOffset spaceSize; omega)

end Quic.CrxCompact.X86_64
