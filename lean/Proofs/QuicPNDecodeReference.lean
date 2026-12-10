import Std.Tactic.BVDecide
import Reference.QuicPNDecode

namespace Quic.PNDecode

/-- Unsigned word arithmetic shared by the three leaf implementations. -/
def wordResult (truncated bits expected : BitVec 64) : Result :=
  let limit : BitVec 64 := 1#64 <<< (62 : Nat)
  let window : BitVec 64 := 1#64 <<< bits.toNat
  if window ≤ truncated then .invalidPacket
  else
    let half := window >>> (1 : Nat)
    let candidate := (expected >>> bits.toNat <<< bits.toNat) + truncated
    let result :=
      if candidate + half ≤ expected ∧ candidate < limit - window then candidate + window
      else if expected + half < candidate ∧ window ≤ candidate then candidate - window
      else candidate
    if result < limit then .ok result.toNat else .invalidPacket

def wordDecode (truncated bits largest : BitVec 64) : Result :=
  if (bits - 8) &&& ~~~(24 : BitVec 64) ≠ 0 then .invalidArgument
  else
    let expected := largest + 1
    if 1#64 <<< (62 : Nat) < expected then .invalidArgument
    else wordResult truncated bits expected

theorem invalidWidth (bits : BitVec 64) :
    (bits - 8) &&& ~~~(24 : BitVec 64) ≠ 0 ↔
      bits ≠ 8 ∧ bits ≠ 16 ∧ bits ≠ 24 ∧ bits ≠ 32 := by bv_decide

private theorem expectedMachine (x : BitVec 64) :
    expectedAfter x =
      (if 1#64 <<< (62 : Nat) < x + 1 then none else some (x + 1).toNat) := by
  have hlimit : (x + 1 < 4611686018427387905#64) ↔
      x = -1 ∨ x < 4611686018427387904#64 := by bv_decide
  rw [BitVec.lt_def, BitVec.lt_def] at hlimit
  change ((x + 1).toNat < 4611686018427387905 ↔
      x = -1 ∨ x.toNat < 4611686018427387904) at hlimit
  simp only [expectedAfter, BitVec.lt_def]
  change (if x = -1 then some 0 else if x.toNat < 4611686018427387904 then
      some (x.toNat + 1) else none) =
    if 4611686018427387904 < (x + 1).toNat then none else some (x + 1).toNat
  by_cases a : x = -1
  · subst x
    decide
  · by_cases b : x.toNat < 4611686018427387904
    · have hn : (x + 1).toNat = x.toNat + 1 := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change x.toNat + 1 < 2 ^ 64; omega)]
        rfl
      simp only [a, b, hn, if_false, if_true]
      rw [if_neg (by omega)]
    · have hn : 4611686018427387904 < (x + 1).toNat := by
        have := mt hlimit.mp (not_or.mpr ⟨a, b⟩)
        omega
      rw [if_neg a, if_neg b, if_pos hn]

private theorem wordResult_correct (truncated expected : BitVec 64)
    (width : Pinned.PacketNumberLength) (bits : BitVec 64)
    (hbits : bits.toNat = 8 * Pinned.numberLength width)
    (he : expected.toNat ≤ 2 ^ 62) :
    wordResult truncated bits expected =
      match Pinned.decodePacketNumber width truncated.toNat expected.toNat with
      | .ok result => .ok result
      | .error _ => .invalidPacket := by
  let W := 256 ^ Pinned.numberLength width
  let E := expected.toNat
  let T := truncated.toNat
  have hw : W = 2 ^ bits.toNat := by
    rw [hbits, Nat.pow_mul]
  have hw' : W ≤ 2 ^ 32 := by
    rw [hw]
    apply Nat.pow_le_pow_right (by decide)
    have h := width.isLt
    unfold Pinned.numberLength at hbits
    omega
  have wb : (1#64 <<< bits.toNat).toNat = W := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (1 * 2 ^ bits.toNat) % 2 ^ 64 = W
    rw [Nat.one_mul, ← hw, Nat.mod_eq_of_lt (by omega)]
  have wh : ((1#64 <<< bits.toNat) >>> (1 : Nat)).toNat = W / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, wb]
  have hb : (expected >>> bits.toNat <<< bits.toNat).toNat = E / W * W := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, ← hw]
    change (E / W * W) % 2 ^ 64 = E / W * W
    exact Nat.mod_eq_of_lt (by have := Nat.div_mul_le_self E W; change E ≤ _ at he; omega)
  have hbase := Nat.div_mul_le_self E W
  change E ≤ _ at he
  let B := (expected >>> bits.toNat <<< bits.toNat) + truncated
  let w := 1#64 <<< bits.toNat
  let H := w >>> (1 : Nat)
  let L := 1#64 <<< (62 : Nat)
  let C := E / W * W + T
  change w.toNat = W at wb
  change H.toNat = W / 2 at wh
  have hlim : L.toNat = 2 ^ 62 := by decide
  have hfinish (v : BitVec 64) (n : Nat) (hvn : v.toNat = n) :
      (if v < L then Result.ok v.toNat else .invalidPacket) =
      if n < 2 ^ 62 then Result.ok n else .invalidPacket := by
    simp only [BitVec.lt_def, hvn, hlim]
  let answer : Nat :=
    if C + W / 2 ≤ E ∧ C < 2 ^ 62 - W then C + W
    else if E + W / 2 < C ∧ W ≤ C then C - W else C
  have hr : (match Pinned.decodePacketNumber width T E with
    | .ok n => Result.ok n
    | .error _ => .invalidPacket) =
      if W ≤ T then .invalidPacket
      else if answer < 2 ^ 62 then .ok answer else .invalidPacket := by
    unfold Pinned.decodePacketNumber
    let err := Pinned.Error.packetNumber T (Pinned.numberLength width) E
    let rest : Except Pinned.Error Nat :=
      if answer < 2 ^ 62 then .ok answer else .error err
    change (match (if W ≤ T ∨ E > 2 ^ 62 then
        (Except.error err : Except Pinned.Error PUnit) >>= (fun _ => rest)
        else (Except.ok PUnit.unit : Except Pinned.Error PUnit) >>= (fun _ => rest)) with
      | Except.ok n => Result.ok n
      | Except.error _ => Result.invalidPacket) = _
    simp only [Nat.not_lt.mpr he, or_false]
    by_cases ht : W ≤ T
    · rw [if_pos ht, if_pos ht]
      rfl
    · rw [if_neg ht, if_neg ht]
      change (match (if answer < 2 ^ 62 then Except.ok answer
          else Except.error err) with | .ok n => Result.ok n | .error _ => .invalidPacket) = _
      by_cases h : answer < 2 ^ 62 <;> simp only [h, if_true, if_false]
  rw [hr]
  change (if w ≤ truncated then Result.invalidPacket else
    let v := if B + H ≤ expected ∧ B < L - w then B + w
      else if expected + H < B ∧ w ≤ B then B - w else B
    if v < L then Result.ok v.toNat else Result.invalidPacket) = _
  by_cases ht : W ≤ T
  · have hwt : w ≤ truncated := by rw [BitVec.le_def, wb]; exact ht
    rw [if_pos hwt, if_pos ht]
  · have hwt : ¬ w ≤ truncated := by rw [BitVec.le_def, wb]; exact ht
    rw [if_neg hwt, if_neg ht]
    have hC : C ≤ 2 ^ 62 + 2 ^ 32 := by dsimp [C]; omega
    have hB : B.toNat = C := by
      change (expected >>> bits.toNat <<< bits.toNat + truncated).toNat = C
      rw [BitVec.toNat_add, hb, Nat.mod_eq_of_lt (show C < 2 ^ 64 by omega)]
    have ha : (B + H ≤ expected ∧ B < L - w) ↔ (C + W / 2 ≤ E ∧ C < 2 ^ 62 - W) := by
      have hwL : w ≤ L := by rw [BitVec.le_def, wb, hlim]; omega
      simp only [BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, hB, wh,
        BitVec.toNat_sub_of_le hwL, wb, hlim, Nat.mod_eq_of_lt (show C + W / 2 < 2 ^ 64 by omega)]
      rfl
    have hs : (expected + H < B ∧ w ≤ B) ↔ (E + W / 2 < C ∧ W ≤ C) := by
      simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_add, wh, hB, wb]
      rw [Nat.mod_eq_of_lt (show E + W / 2 < 2 ^ 64 by omega)]
    dsimp only
    unfold answer
    by_cases h : C + W / 2 ≤ E ∧ C < 2 ^ 62 - W
    · rw [if_pos (ha.mpr h), if_pos h]
      apply hfinish
      rw [BitVec.toNat_add, hB, wb, Nat.mod_eq_of_lt (show C + W < 2 ^ 64 by omega)]
    · rw [if_neg (mt ha.mp h), if_neg h]
      by_cases h' : E + W / 2 < C ∧ W ≤ C
      · rw [if_pos (hs.mpr h'), if_pos h']
        apply hfinish
        rw [BitVec.toNat_sub_of_le (hs.mpr h').2, hB, wb]
      · rw [if_neg (mt hs.mp h'), if_neg h']
        exact hfinish B C hB

private theorem validBits_correct (truncated bits largest : BitVec 64)
    (width : Pinned.PacketNumberLength)
    (valid : (bits - 8) &&& ~~~(24 : BitVec 64) = 0)
    (hw : widthOfBits bits.toNat = some width)
    (hbits : bits.toNat = 8 * Pinned.numberLength width) :
    wordDecode truncated bits largest = decode truncated bits largest := by
  simp only [wordDecode, decode, valid, ne_eq, not_true_eq_false, if_false,
    expectedMachine, hw]
  by_cases h : 1#64 <<< (62 : Nat) < largest + 1
  · simp only [h, if_true]
  · simp only [h, if_false]
    apply wordResult_correct truncated (largest + 1) width bits hbits
    rw [BitVec.lt_def] at h
    exact Nat.le_of_not_gt h

theorem wordDecode_correct (truncated bits largest : BitVec 64) :
    wordDecode truncated bits largest = decode truncated bits largest := by
  by_cases h : (bits - 8) &&& ~~~(24 : BitVec 64) ≠ 0
  · have ⟨h8, h16, h24, h32⟩ := (invalidWidth bits).mp h
    have hn (n : Nat) (hne : bits ≠ BitVec.ofNat 64 n) : bits.toNat ≠ n := by
      intro eq
      apply hne
      rw [← eq]
      exact (BitVec.ofNat_toNat 64 bits).symm
    have n8 := hn 8 h8
    have n16 := hn 16 h16
    have n24 := hn 24 h24
    have n32 := hn 32 h32
    have hwidth : widthOfBits bits.toNat = none := by
      unfold widthOfBits
      split <;> first | contradiction | rfl
    rw [wordDecode, if_pos h, decode, hwidth]
  · have choices : bits = 8 ∨ bits = 16 ∨ bits = 24 ∨ bits = 32 := by
      by_cases c : bits = 8 ∨ bits = 16 ∨ bits = 24 ∨ bits = 32
      · exact c
      · simp only [not_or] at c
        exact False.elim (h ((invalidWidth bits).mpr c))
    rcases choices with rfl | rfl | rfl | rfl
    · exact validBits_correct truncated 8 largest 0 rfl rfl rfl
    · exact validBits_correct truncated 16 largest 1 rfl rfl rfl
    · exact validBits_correct truncated 24 largest 2 rfl rfl rfl
    · exact validBits_correct truncated 32 largest 3 rfl rfl rfl

end Quic.PNDecode
