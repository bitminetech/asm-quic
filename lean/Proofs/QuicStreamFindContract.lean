import Expected.QuicStreamFindContract
import Proofs.QuicStreamFindBounds

namespace Quic.StreamFind.Registered

open Quic.Baseline Quic.Put24.Contract

private theorem fetch_size (p : Profile) (site : Nat × Nat) (present : site ∈ instructions p) :
    0 < site.2 ∧ site.1 + (if p = .linuxRV then 4 else site.2) ≤ (fetchImage p).length := by
  have sizes : (instructions p).all (fun site =>
      decide (0 < site.2 ∧ site.1 + (if p = .linuxRV then 4 else site.2) ≤ (fetchImage p).length)) = true := by
    cases p <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp sizes site present)

theorem footprint_from_extents (p : Profile) (k : Public) (e : Extents p k)
    {storage : Table} {n : Nat} (linked : Links storage n k.slots)
    (layout : ∀ index : Word, index.toNat < n → ∃ l : StreamAt.Layout k.table index,
      l.stateBase = k.buffers.state ∧ l.stateSize = k.stateSize) : Footprint p k := by
  constructor
  · intro access present
    simp only [fetches, List.mem_flatMap] at present
    obtain ⟨off, _, site, inSite, member⟩ := present
    have siteFound := (List.mem_filter.mp inSite).1
    obtain ⟨offset, width⟩ := site
    obtain ⟨positive, fits⟩ := fetch_size p (offset, width) siteFound
    by_cases rv : p = .linuxRV
    · subst p
      simp only [if_true] at fits member
      split at member
      · obtain rfl := List.mem_singleton.mp member
        exact offset_fits _ _ offset 4 e.text fits (by decide)
      · split at member
        · obtain rfl := List.mem_singleton.mp member
          exact offset_fits _ _ offset 2 e.text (by omega) (by decide)
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
          rcases member with rfl | rfl
          · exact offset_fits _ _ offset 2 e.text (by omega) (by decide)
          · have sum : k.entry + BitVec.ofNat 64 offset + 2#64 =
                k.entry + BitVec.ofNat 64 (offset + 2) := by
              simp only [BitVec.ofNat_add, BitVec.add_assoc]
            change Fits _ (Event.mk .fetch (k.entry + BitVec.ofNat 64 offset + 2#64) 2)
            rw [sum]
            exact offset_fits _ _ (offset + 2) 2 e.text (by omega) (by decide)
    · simp only [if_neg rv] at fits member
      obtain rfl := List.mem_singleton.mp member
      exact offset_fits _ _ offset width e.text fits positive
  · intro access member
    simp only [dataEvents, trace, List.mem_append, List.mem_map, List.map_cons, List.map_nil] at member
    rcases member with ⟨⟨addr, width⟩, present, rfl⟩ | only
    · exact (expectedReads_fit linked k.buffers p k.table k.query k.stateSize layout e.state
        e.stateMetadata e.head e.query e.stack (addr, width) present).1
    · obtain rfl := List.mem_singleton.mp only
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem equal_from_completed (m : Machine p)
    (replay : ∀ load s, m.admitted load s →
      ∃ t, m.completed load s (trace p (m.key load s)) t ∧
        m.Output load s t ∧ m.returned load s t ∧ m.status t = some 0)
    (unique : ∀ load s left right x y, m.completed load s left x → m.completed load s right y →
      left = right ∧ x = y)
    (bounded : ∀ load s, m.admitted load s → Footprint p (m.key load s)) :
    Equal m.Requirements := by
  have run : ∀ load s events t, m.admitted load s → m.completed load s events t →
      events = trace p (m.key load s) ∧ m.Output load s t ∧ m.returned load s t ∧ m.status t = some 0 := by
    intro load s events t admitted actual
    obtain ⟨other, complete, verified⟩ := replay load s admitted
    obtain ⟨ordered, state⟩ := unique load s _ _ t other actual complete
    exact ⟨ordered, state ▸ verified⟩
  unfold Machine.Requirements
  apply equal_of_evidence
  · exact direct_target_after_slide p
  · exact fun load s events t h actual => (run load s events t h actual).2.2.2
  · intro load s events t h actual
    rw [(run load s events t h actual).2.2.2]
    decide
  · exact fun load s events t h actual => (run load s events t h actual).2.1
  · intro load s events t h actual key same i hi
    rw [← same]
    exact (run load s events t h actual).2.1.2.2 i hi
  · intro load s events t h actual failed
    exact (failed (run load s events t h actual).2.2.2).elim
  · intro load s events t h actual
    obtain ⟨_, out, _, status⟩ := run load s events t h actual
    exact ⟨status, out⟩
  · exact fun load s _ _ h _ => bounded load s h
  · exact fun load s events t h actual => (run load s events t h actual).2.2.1
  · constructor
    · intro load s h
      obtain ⟨t, fetched, _⟩ := replay load s h
      exact ⟨t, fetched⟩
    · intro load s events t h actual
      rw [(run load s events t h actual).1]
      simpa only [trace, List.length_map] using path_bound p (m.key load s).query (m.key load s).slots
  · exact ⟨fun load s events t h actual => (run load s events t h actual).1,
      fun _ _ _ same => congrArg _ same⟩
  · intro load s events t h actual
    obtain ⟨_, out, _, status⟩ := run load s events t h actual
    exact ⟨status, out⟩
  · exact fun _ _ _ _ _ same => congrArg _ same
  · intro load s _ _ _ _ e member
    simp only [dataEvents, List.mem_append, List.mem_map] at member
    rcases member with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

end Quic.StreamFind.Registered
