import Expected.QuicDetectLossContract

namespace Quic.DetectLoss

open Quic.Put24.Contract (Profile)
open Expected (ownStack)

structure FrameArea where
  offset : Nat
  size : Nat
  deriving DecidableEq

def FrameArea.endOffset (area : FrameArea) : Nat :=
  area.offset + area.size

/-- Stack offsets are relative to the detector's stack pointer after allocation. -/
def frameAreas : Profile → List FrameArea
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨0, 32⟩, ⟨32, 16⟩, ⟨48, 16⟩, ⟨64, 48⟩, ⟨112, 8⟩, ⟨120, 48⟩, ⟨168, 8⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨0, 96⟩, ⟨96, 16⟩, ⟨112, 16⟩, ⟨128, 48⟩]
  | .linuxRV =>
    [⟨0, 112⟩, ⟨112, 16⟩, ⟨128, 16⟩, ⟨144, 48⟩]

theorem frameAreasFit (p : Profile) :
    (frameAreas p).all (fun a => decide (a.endOffset ≤ ownStack p)) = true := by
  cases p <;> decide +kernel

theorem frameAreasSeparated (p : Profile) :
    (frameAreas p).all (fun a => (frameAreas p).all
      (fun b => decide (a = b ∨ a.endOffset ≤ b.offset ∨ b.endOffset ≤ a.offset))) = true := by
  cases p <;> decide +kernel

theorem frameAreaLength (p : Profile) :
    ((frameAreas p).map FrameArea.size).sum = ownStack p := by
  cases p <;> decide +kernel

/-- If a ring buddy allocation has order at least 7, its payload always leaves
112 bytes after its whole 128-byte records. Hence the 24-byte trailer fits. -/
theorem historyTrailerFits (order : Nat) (minOrder : 7 ≤ order) :
    let payload := 2^order - 16
    payload = 128 * (payload / 128) + 112 ∧
    128 * (payload / 128) + 24 ≤ payload := by
  obtain ⟨k, hk⟩ : ∃ k, order = k + 7 := ⟨order - 7, by omega⟩
  subst order
  rw [Nat.pow_add]
  change 2^k * 128 - 16 = 128 * ((2^k * 128 - 16) / 128) + 112 ∧
    128 * ((2^k * 128 - 16) / 128) + 24 ≤ 2^k * 128 - 16
  have positive : 0 < 2^k := Nat.two_pow_pos k
  omega

open Quic.Baseline (Region)
open Expected (Word fits)

theorem offsetFits (region : Region) (offset width : Nat)
    (valid : region.Valid) (nonempty : 0 < width) (contained : offset + width ≤ region.size) :
    fits region (region.base + BitVec.ofNat 64 offset) width := by
  unfold Region.Valid at valid
  have bounded : offset < 2^64 := by omega
  have nowrap : region.base.toNat + offset < 2^64 := by omega
  unfold fits
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded, Nat.mod_eq_of_lt nowrap]
  omega

/-- The ring mapper's single subtraction implements modulo capacity whenever
head and logical index are inside the allocated ring. -/
theorem ringIndex (capacity head index : Nat)
    (headValid : head < capacity) (indexValid : index < capacity) :
    (if head + index < capacity then head + index else head + index - capacity) =
      (head + index) % capacity := by
  split
  · rename_i inside
    exact (Nat.mod_eq_of_lt inside).symm
  · rename_i wrapped
    rw [Nat.mod_eq_sub_mod (by omega : capacity ≤ head + index),
      Nat.mod_eq_of_lt (by omega : head + index - capacity < capacity)]

theorem ringIndexInjective (capacity head i j : Nat)
    (headValid : head < capacity) (iValid : i < capacity) (jValid : j < capacity)
    (mapped : (head + i) % capacity = (head + j) % capacity) : i = j := by
  rw [← ringIndex capacity head i headValid iValid, ← ringIndex capacity head j headValid jValid] at mapped
  split at mapped <;> split at mapped <;> omega

theorem recordFieldFits (region : Region) (start capacity head index field width : Nat)
    (valid : region.Valid) (headValid : head < capacity) (indexValid : index < capacity)
    (ringFits : start + 128 * capacity ≤ region.size)
    (fieldFits : field + width ≤ 128) (nonempty : 0 < width) :
    fits region (region.base + BitVec.ofNat 64
      (start + 128 * ((head + index) % capacity) + field)) width := by
  have mapped : (head + index) % capacity < capacity := by
    rw [← ringIndex capacity head index headValid indexValid]
    split <;> omega
  apply offsetFits region _ _ valid nonempty
  omega

/-- A record holds its metadata and all six 16-byte frame references. -/
theorem recordRefFits (region : Region) (start capacity head index ref : Nat)
    (valid : region.Valid) (headValid : head < capacity) (indexValid : index < capacity)
    (ringFits : start + 128 * capacity ≤ region.size) (refValid : ref < 6) :
    fits region (region.base + BitVec.ofNat 64
      (start + 128 * ((head + index) % capacity) + (24 + 16 * ref))) 16 := by
  exact recordFieldFits region start capacity head index (24 + 16 * ref) 16 valid
    headValid indexValid ringFits (by omega) (by decide)

theorem trailerWordFits (region : Region) (start capacity word : Nat)
    (valid : region.Valid) (trailerFits : start + 128 * capacity + 24 ≤ region.size)
    (wordValid : word < 3) :
    fits region (region.base + BitVec.ofNat 64 (start + 128 * capacity + 8 * word)) 8 := by
  apply offsetFits region _ _ valid (by decide)
  omega

theorem historyWordFits (region : Region) (start capacity count cursor word : Nat)
    (valid : region.Valid) (bufferFits : start + 24 * capacity ≤ region.size)
    (capacityValid : count ≤ capacity) (cursorValid : cursor < count) (wordValid : word < 3) :
    fits region (region.base + BitVec.ofNat 64 (start + 24 * cursor + 8 * word)) 8 := by
  apply offsetFits region _ _ valid (by decide)
  omega

/-- An advancing inner cursor uses one history entry per successful iteration.
Its fuel is shared across the entire packet scan. -/
theorem cursorFuel (capacity cursor remaining : Nat)
    (live : 0 < remaining) (invariant : cursor + remaining ≤ capacity) :
    cursor + 1 + (remaining - 1) ≤ capacity ∧ remaining - 1 < remaining := by
  omega

end Quic.DetectLoss
