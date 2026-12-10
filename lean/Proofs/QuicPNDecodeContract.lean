import Expected.QuicPNDecodeContract
import Proofs.QuicPut24Contract

namespace Quic.PNDecode.Registered

open Quic.Baseline Quic.Put24.Contract

private theorem packet_bound (w : Pinned.PacketNumberLength) (t e n : Nat)
    (h : Pinned.decodePacketNumber w t e = .ok n) : n < 2 ^ 62 := by
  let window := 256 ^ Pinned.numberLength w
  let candidate := e / window * window + t
  let answer :=
    if candidate + window / 2 ≤ e ∧ candidate < 2 ^ 62 - window then candidate + window
    else if e + window / 2 < candidate ∧ window ≤ candidate then candidate - window else candidate
  let err := Pinned.Error.packetNumber t (Pinned.numberLength w) e
  let rest : Except Pinned.Error Nat := if answer < 2 ^ 62 then .ok answer else .error err
  change (if window ≤ t ∨ e > 2 ^ 62 then
      (Except.error err : Except Pinned.Error PUnit) >>= (fun _ => rest)
    else (Except.ok PUnit.unit : Except Pinned.Error PUnit) >>= (fun _ => rest)) = .ok n at h
  split at h
  · exact nomatch h
  · change rest = .ok n at h
    unfold rest at h
    split at h
    next within => exact (Except.ok.inj h) ▸ within
    next => contradiction

private theorem decoded_bound (x : Input) (n : Nat) (h : x.result = .ok n) : n < 2 ^ 62 := by
  unfold Input.result decode at h
  split at h
  next width expected _ _ =>
    split at h
    next value hresult =>
      cases h
      exact packet_bound width x.truncated.toNat expected n hresult
    next => contradiction
  next => contradiction

private theorem no_capacity (r : Result) : r.status ≠ 1 := by cases r <;> simp [Result.status]

private theorem failed_word (x : Input) (h : x.result.status ≠ 0) : x.word = 0 := by
  unfold Input.word
  split
  next eq => exact (h (by simp [eq, Result.status])).elim
  all_goals rfl

private theorem data_shape (p : Profile) (k : Public) :
    dataAccesses (trace p k) = [⟨.read, k.truncated, 8⟩, ⟨.read, k.bits, 8⟩,
      ⟨.read, k.largest, 8⟩, ⟨.write, k.output, 8⟩] ++
      (if p.stack = 8 then [⟨.read, k.stack, 8⟩] else []) := by
  cases p <;> rfl

theorem footprint_from_extent (p : Profile) (k : Public)
    (text : (Region.mk k.entry (fetchExtent p)).Valid) : Footprint p k := by
  constructor
  · intro e he
    obtain ⟨⟨offset, width⟩, site, rfl⟩ := List.mem_map.mp he
    have all : (fetchSites p).all
        (fun (off, n) => decide (off + n ≤ fetchExtent p ∧ 0 < n)) = true := by
      cases p <;> decide
    have checked := of_decide_eq_true (List.all_eq_true.mp all (offset, width) site)
    exact offset_fits k.entry (fetchExtent p) offset width text checked.1 checked.2
  · intro e he
    rw [data_shape] at he
    simp only [List.cons_append, List.nil_append, List.mem_cons] at he
    rcases he with rfl | rfl | rfl | rfl | he
    · exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · split at he
      next h =>
        cases List.mem_singleton.mp he
        exact Or.inr (Or.inr (Or.inr ⟨Nat.le_refl _, by rw [h]; exact Nat.le_refl _⟩))
      next => simp at he

theorem equal_from_fetched (m : Machine p)
    (replay : ∀ load s, m.admitted load s →
      ∃ t, m.fetched load s (trace p (m.publicKey load s)) t ∧
        m.Output s t ∧ m.returned load s t ∧ m.status t = some (m.input s).result.status)
    (unique : ∀ load s left right a b, m.fetched load s left a → m.fetched load s right b →
      left = right ∧ a = b)
    (bounded : ∀ load s, m.admitted load s → Footprint p (m.publicKey load s)) :
    Equal m.Requirements := by
  have run : ∀ load s events t, m.admitted load s → m.fetched load s events t →
      events = trace p (m.publicKey load s) ∧ m.Output s t ∧
        m.returned load s t ∧ m.status t = some (m.input s).result.status := by
    intro load s events t h actual
    obtain ⟨result, fetched, spec⟩ := replay load s h
    obtain ⟨schedule, same⟩ := unique load s _ _ t result actual fetched
    exact ⟨schedule, same ▸ spec⟩
  have observed : ∀ load s events t, m.admitted load s → m.fetched load s events t →
      events = trace p (m.publicKey load s) := fun load s events t h actual => (run load s events t h actual).1
  unfold Machine.Requirements
  apply equal_of_evidence
  · exact direct_target_after_slide p
  · exact fun load s es t h actual => (run load s es t h actual).2.2.2
  · intro load s es t h actual
    rw [(run load s es t h actual).2.2.2]
    exact fun eq => no_capacity (m.input s).result (Option.some.inj eq)
  · intro load s es t h actual
    exact ⟨(run load s es t h actual).2.1, decoded_bound (m.input s)⟩
  · intro load s a other b es fs h ha fetched fetchedOther same
    obtain ⟨_, out, _, status⟩ := run load s es a h fetched
    obtain ⟨_, outOther, _, statusOther⟩ := run load other fs b ha fetchedOther
    constructor
    · rw [status, statusOther, same]
    · intro i hi
      rw [out.2.2 i hi, outOther.2.2 i hi, same]
  · intro load s es t h actual failed
    obtain ⟨_, out, _, status⟩ := run load s es t h actual
    rw [status] at failed
    exact ⟨out.1.trans (congrArg (m.store s) (failed_word (m.input s) (fun h => failed (congrArg some h)))), out.2.1⟩
  · exact fun load s es t h actual => (run load s es t h actual).2.1.2.1
  · exact fun load s _ _ h _ => bounded load s h
  · exact fun load s es t h actual => (run load s es t h actual).2.2.1
  · constructor
    · intro load s h
      obtain ⟨t, fetched, _⟩ := replay load s h
      exact ⟨t, fetched⟩
    · intro load s es t h actual
      rw [observed load s es t h actual]
      simp [trace, List.length_map]
  · refine ⟨observed, ?_⟩
    intro load s a other b es fs h ha first second same
    rw [observed load s es a h first, observed load other fs b ha second, same]
  · intro load s es t h actual
    obtain ⟨_, out, _, status⟩ := run load s es t h actual
    exact ⟨status, out⟩
  · exact fun _ _ _ _ _ same => congrArg _ same
  · intro load s _ _ _ _ e event
    rw [data_shape] at event
    simp only [List.cons_append, List.nil_append, List.mem_cons] at event
    rcases event with rfl | rfl | rfl | rfl | event
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · split at event
      next =>
        cases List.mem_singleton.mp event
        exact Or.inl rfl
      next => simp at event

end Quic.PNDecode.Registered
