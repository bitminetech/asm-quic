import Proofs.QuicPNDecodeReference
import Init.Data.BitVec.Bitblast

namespace Quic.PNDecode.RISCV64Fixed

private abbrev flag (test : Prop) [Decidable test] : BitVec 64 :=
  if test then 1 else 0

/-- Data dependencies in the RV64 register sequence after the three loads.
Unsigned comparison results are words, and subtraction from zero expands a
one-bit condition into the mask consumed by the corresponding AND. -/
def arithmeticWords (truncated bits largest : BitVec 64) : BitVec 64 × BitVec 64 :=
  let count := (bits.setWidth 6).toNat
  let expected := largest + 1
  let limit : BitVec 64 := 1#64 <<< (62 : Nat)
  let invalidArgument := flag (0 < (bits + (-8)) &&& (-25)) ||| flag (limit < expected)
  let window := 1#64 <<< count
  let validTruncated := flag (truncated < window)
  let half := window >>> (1 : Nat)
  let initial := (expected >>> count <<< count) + truncated
  let plus := (flag (expected < initial + half) ^^^ 1) &&& flag (initial < limit - window)
  let minus := flag (expected + half < initial) &&& ((flag (initial < window) ||| plus) ^^^ 1)
  let candidate := initial + (window &&& (0 - plus)) - (window &&& (0 - minus))
  let invalidPacket := (flag (candidate < limit) &&& validTruncated) ^^^ 1
  let argumentMask := 0 - invalidArgument
  let status := (argumentMask &&& 2) ||| ((argumentMask ^^^ (-1)) &&& ((0 - invalidPacket) &&& 3))
  (status, candidate &&& (0 - flag (status < 1)))

private theorem count_eq (bits : BitVec 64) : (bits.setWidth 6).toNat = bits.toNat % 64 := by
  simp

private theorem addNegativeEight (bits : BitVec 64) : bits + (-8) = bits - 8 :=
  (BitVec.sub_eq_add_neg _ _).symm

theorem arithmeticWords_correct (truncated bits largest : BitVec 64) :
    arithmeticWords truncated bits largest = resultWords (decode truncated bits largest) := by
  rw [← selectedWords_correct]
  simp only [arithmeticWords, selectedWords, count_eq, addNegativeEight]
  generalize largest + 1 = expected
  generalize 1#64 <<< (62 : Nat) = limit
  generalize 1#64 <<< (bits.toNat % 64) = window
  generalize (expected >>> (bits.toNat % 64) <<< (bits.toNat % 64)) + truncated = initial
  generalize window >>> (1 : Nat) = half
  have not25 : (-25 : BitVec 64) = ~~~24 := by decide
  have all (v : BitVec 64) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  have not24 : (~~~24 : BitVec 64) = 18446744073709551591#64 := by decide
  simp only [not25, not24]
  have pos (v : BitVec 64) : 0 < v ↔ v ≠ 0 := by
    change 0 < v.toNat ↔ v ≠ 0
    rw [Nat.pos_iff_ne_zero]
    exact not_congr ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => congrArg BitVec.toNat h⟩
  simp only [pos]
  have candidateEq :
      let plus := (flag (expected < initial + half) ^^^ 1) &&& flag (initial < limit - window)
      let minus := flag (expected + half < initial) &&& ((flag (initial < window) ||| plus) ^^^ 1)
      initial + (window &&& (0 - plus)) - (window &&& (0 - minus)) =
        if initial + half ≤ expected then
          if initial < limit - window then initial + window else
            if expected + half < initial then if window ≤ initial then initial - window else initial else initial
        else if expected + half < initial then if window ≤ initial then initial - window else initial else initial := by
    simp only [← BitVec.not_lt (x := expected) (y := initial + half),
      ← BitVec.not_lt (x := initial) (y := window)]
    by_cases upper1 : expected < initial + half <;>
      by_cases upper2 : initial < limit - window <;>
      by_cases lower1 : expected + half < initial <;>
      by_cases lower2 : initial < window <;>
      simp (config := {decide := true}) [flag, upper1, upper2, lower1, lower2, all]
  -- Normalize the mask operations separately from the window selection.
  dsimp only at candidateEq
  simp only [candidateEq]
  generalize (if initial + half ≤ expected then
    if initial < limit - window then initial + window else
      if expected + half < initial then if window ≤ initial then initial - window else initial else initial
    else if expected + half < initial then if window ≤ initial then initial - window else initial else initial) = candidate
  simp only [← BitVec.not_lt (x := truncated) (y := window),
    ← BitVec.not_lt (x := candidate) (y := limit)]
  generalize (bits - 8) &&& 18446744073709551591#64 = maskedWidth
  by_cases width : maskedWidth = 0#64 <;>
    by_cases arg : limit < expected <;>
    by_cases tr : truncated < window <;>
    by_cases cand : candidate < limit <;>
    simp (config := {decide := true}) [flag, width, arg, tr, cand, all]

end Quic.PNDecode.RISCV64Fixed
