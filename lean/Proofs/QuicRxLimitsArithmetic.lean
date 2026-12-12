import Expected.QuicRxLimitsReference

namespace Quic.RxLimits

abbrev exceedsEnd (r : Request) : Prop := 0x4000000000000000 ≤ r.endOffset

abbrev regressed (s : ReceiveState) (r : Request) : Prop := r.endOffset < s.streamSeen

abbrev advances (s : ReceiveState) (r : Request) : Prop := s.streamSeen < r.endOffset

def delta (s : ReceiveState) (r : Request) : Word := r.endOffset - s.streamSeen

def wrappedTotal (s : ReceiveState) (r : Request) : Word := s.connectionSeen + delta s r

abbrev wrapped (s : ReceiveState) (r : Request) : Prop := wrappedTotal s r < s.connectionSeen

abbrev violatesFinal (s : ReceiveState) (r : Request) : Prop :=
  s.streamFinal < r.endOffset ∨
  r.declaresFinal ≠ 0 ∧
    ((s.streamFinal ≠ noFinal ∧ s.streamFinal ≠ r.endOffset) ∨ regressed s r)

def wordOutcome (s : ReceiveState) (r : Request) : Outcome :=
  if exceedsEnd r then ⟨.flowControl, s⟩
  else if violatesFinal s r then ⟨.finalSize, s⟩
  else if s.streamMax < r.endOffset ∨
      (advances s r ∧ (wrapped s r ∨ s.connectionMax < wrappedTotal s r)) then
    ⟨.flowControl, s⟩
  else ⟨.accepted, {
    s with
      streamSeen := if advances s r then r.endOffset else s.streamSeen
      streamFinal := if r.declaresFinal ≠ 0 then r.endOffset else s.streamFinal
      connectionSeen := if advances s r then wrappedTotal s r else s.connectionSeen }⟩

theorem end_limit : endLimit = 0x4000000000000000 := by decide +kernel

theorem delta_toNat (s : ReceiveState) (r : Request) (extend : advances s r) :
    (delta s r).toNat = r.endOffset.toNat - s.streamSeen.toNat := by
  unfold delta
  change s.streamSeen.toNat < r.endOffset.toNat at extend
  have a := r.endOffset.isLt
  have b := s.streamSeen.isLt
  rw [BitVec.toNat_sub]
  change (2^64 - s.streamSeen.toNat + r.endOffset.toNat) % (2^64) = _
  have rewriteSum : 2^64 - s.streamSeen.toNat + r.endOffset.toNat =
      (r.endOffset.toNat - s.streamSeen.toNat) + 2^64 := by omega
  rw [rewriteSum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem wrap_iff (s : ReceiveState) (r : Request) :
    wrapped s r ↔ 2 ^ 64 ≤ s.connectionSeen.toNat + (delta s r).toNat := by
  change (wrappedTotal s r).toNat < s.connectionSeen.toNat ↔ _
  rw [show (wrappedTotal s r).toNat =
    (s.connectionSeen.toNat + (delta s r).toNat) % 2^64 from BitVec.toNat_add ..]
  have a := s.connectionSeen.isLt
  have b := (delta s r).isLt
  by_cases h : 2^64 ≤ s.connectionSeen.toNat + (delta s r).toNat
  · have sum : s.connectionSeen.toNat + (delta s r).toNat =
        (s.connectionSeen.toNat + (delta s r).toNat - 2^64) + 2^64 := by omega
    rw [sum, Nat.add_mod_right]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem violatesFinal_iff (s : ReceiveState) (r : Request) :
    violatesFinal s r ↔
      (s.streamFinal ≠ noFinal ∧ (s.streamFinal.toNat < r.endOffset.toNat ∨
        (r.declaresFinal ≠ 0 ∧ s.streamFinal ≠ r.endOffset))) ∨
      (r.declaresFinal ≠ 0 ∧ r.endOffset.toNat < s.streamSeen.toNat) := by
  unfold violatesFinal regressed
  change (s.streamFinal.toNat < r.endOffset.toNat ∨ r.declaresFinal ≠ 0 ∧
    ((s.streamFinal ≠ noFinal ∧ s.streamFinal ≠ r.endOffset) ∨
      r.endOffset.toNat < s.streamSeen.toNat)) ↔ _
  by_cases h : s.streamFinal = noFinal
  · have eq : s.streamFinal.toNat = 2^64-1 := by rw [h]; decide +kernel
    have bound := r.endOffset.isLt
    have noPast : ¬noFinal.toNat < r.endOffset.toNat := by rw [← h]; omega
    have same : ¬(noFinal ≠ noFinal) := fun h => h rfl
    simp only [h, noPast, same, false_and, false_or]
  · by_cases p : s.streamFinal.toNat < r.endOffset.toNat <;>
      by_cases f : r.declaresFinal = 0 <;>
      by_cases c : s.streamFinal = r.endOffset <;> simp [h, p, f, c] <;> first | exact fun h _ => h | assumption

theorem wordOutcome_eq_reference (s : ReceiveState) (r : Request) :
    wordOutcome s r = reference s r := by
  unfold wordOutcome reference
  dsimp only
  simp only [violatesFinal_iff, end_limit]
  change (if (0x4000000000000000#64).toNat ≤ r.endOffset.toNat then _ else _) = _
  change (if 0x4000000000000000 ≤ r.endOffset.toNat then _ else _) = _
  split
  · rfl
  · split
    · rfl
    · by_cases advance : advances s r
      · have greater : s.streamSeen.toNat < r.endOffset.toNat := advance
        have maxEq := Nat.max_eq_left (Nat.le_of_lt greater)
        have deltaEq := delta_toNat s r advance
        have sumEq : (wrappedTotal s r).toNat =
            (s.connectionSeen.toNat + (r.endOffset.toNat - s.streamSeen.toNat)) % 2^64 := by
          simp only [wrappedTotal, BitVec.toNat_add, deltaEq]
        rw [maxEq]
        by_cases overflow : wrapped s r
        · have bad : s.connectionMax.toNat < s.connectionSeen.toNat +
              (r.endOffset.toNat - s.streamSeen.toNat) := by
            have big := (wrap_iff s r).1 overflow
            rw [deltaEq] at big
            have limitBound := s.connectionMax.isLt
            omega
          simp [advance, greater, overflow, bad]
        · have good : s.connectionSeen.toNat + (r.endOffset.toNat - s.streamSeen.toNat) < 2^64 := by
            have small := mt (wrap_iff s r).2 overflow
            rw [deltaEq] at small
            omega
          have exactTotal : (wrappedTotal s r).toNat =
              s.connectionSeen.toNat + (r.endOffset.toNat - s.streamSeen.toNat) :=
            sumEq.trans (Nat.mod_eq_of_lt good)
          have bits : BitVec.ofNat 64 (wrappedTotal s r).toNat = wrappedTotal s r := by simp
          rw [exactTotal] at bits
          simp only [advance, overflow, false_or, true_and, if_true]
          change (if s.streamMax.toNat < r.endOffset.toNat ∨
              s.connectionMax.toNat < (wrappedTotal s r).toNat then _ else _) = _
          rw [exactTotal, bits]
          simp [greater]
      · have greater : ¬ s.streamSeen.toNat < r.endOffset.toNat := advance
        have maxEq := Nat.max_eq_right (Nat.le_of_not_gt greater)
        simp only [advance, greater, false_and, or_false, maxEq, Nat.sub_self,
          Nat.add_zero, BitVec.ofNat_toNat, if_false]
        rfl

end Quic.RxLimits
