import Expected.QuicPersistentCongestionReference

namespace Quic.PersistentCongestion

private theorem lt_fold_max (d : Nat) (spans : List Nat) :
    d < spans.foldr max 0 ↔ ∃ span ∈ spans, d < span := by
  induction spans with
  | nil => simp
  | cons head tail ih =>
    simp only [List.foldr_cons, List.mem_cons, exists_eq_or_imp]
    rw [← ih]
    omega

private def spans (first : Word) (history : List Packet) : List Nat :=
  history.flatMap fun a => history.filterMap fun b =>
    if interval first history a b then some (b.sent.toNat - a.sent.toNat) else none

private theorem mem_spans {first : Word} {history : List Packet} {n : Nat} :
    n ∈ spans first history ↔
    ∃ a ∈ history, ∃ b ∈ history,
      interval first history a b = true ∧ n = b.sent.toNat - a.sent.toNat := by
  simp only [spans, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    split at h
    · rename_i qualifies
      exact ⟨a, ha, b, hb, qualifies, (Option.some.inj h).symm⟩
    · contradiction
  · rintro ⟨a, ha, b, hb, qualifies, rfl⟩
    exact ⟨a, ha, b, hb, by simp [qualifies]⟩

private theorem interval_iff {first : Word} {history : List Packet} {a b : Packet} :
    interval first history a b = true ↔
      (first.toNat < a.sent.toNat ∧ a.eliciting = true ∧ a.lostInBatch = true) ∧
      (first.toNat < b.sent.toNat ∧ b.eliciting = true ∧ b.lostInBatch = true) ∧
      (∀ seen ∈ history, seen.acknowledged = true →
        ¬(a.sent.toNat < seen.sent.toNat ∧ seen.sent.toNat < b.sent.toNat)) := by
  simp [interval, eligible, interrupts, Bool.and_eq_true, and_assoc]

theorem reference : ReferenceExpected := by
  intro state history
  change (spans state.firstRTT history).foldr max 0 < 2^64 ∧
    (state.duration < (spans state.firstRTT history).foldr max 0 ↔ state.establishes history) ∧
    (state.firstRTT = noSample → (spans state.firstRTT history).foldr max 0 = 0)
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.lt_of_not_ge
    intro large
    have above : 2^64 - 1 < (spans state.firstRTT history).foldr max 0 := by omega
    obtain ⟨n, mem, bound⟩ := (lt_fold_max _ _).mp above
    obtain ⟨a, _, b, _, _, rfl⟩ := mem_spans.mp mem
    have := b.sent.isLt
    omega
  · rw [lt_fold_max]
    constructor
    · rintro ⟨n, mem, bound⟩
      obtain ⟨a, ha, b, hb, qualifies, rfl⟩ := mem_spans.mp mem
      rcases interval_iff.mp qualifies with ⟨⟨af, ae, al⟩, ⟨bf, be, bl⟩, none⟩
      exact ⟨a, ha, b, hb, al, bl, ae, be, af, bf, by omega, none⟩
    · rintro ⟨a, ha, b, hb, al, bl, ae, be, af, bf, longer, none⟩
      exact ⟨_, mem_spans.mpr ⟨a, ha, b, hb, interval_iff.mpr
        ⟨⟨af, ae, al⟩, ⟨bf, be, bl⟩, none⟩, rfl⟩, by omega⟩
  · intro unset
    apply Nat.eq_zero_of_not_pos
    rw [lt_fold_max]
    rintro ⟨n, mem, _⟩
    obtain ⟨a, _, _, _, qualifies, _⟩ := mem_spans.mp mem
    have af := (interval_iff.mp qualifies).1.1
    have bound := a.sent.isLt
    rw [unset] at af
    change 18446744073709551615 < a.sent.toNat at af
    omega

end Quic.PersistentCongestion
