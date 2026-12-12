import Expected.QuicConnFindContract
import Proofs.QuicPut24Contract
import Proofs.QuicConnFindReference

namespace Quic.ConnFind.Registered

open Quic.Baseline Quic.Put24.Contract

set_option maxRecDepth 1048576
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

theorem observedData_kind (p : Profile) (k : Public) (off : Nat) (e : Event) :
    e ∈ accesses (data p k off) → e.kind = .read ∨ e.kind = .write := by
  unfold accesses
  simp only [List.mem_append, List.mem_map]
  rintro (⟨⟨_, _⟩, _, rfl⟩ | ⟨⟨_, _⟩, _, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem offset_from_table (input : Inputs) (h : input.table.toNat = ConnAt.tableOffset) :
    input.offset = BitVec.ofNat 64 (ConnAt.tableOffset + input.index * ConnAt.stride) := by
  rw [Inputs.offset, ConnAt.slotOffset, h]

theorem slotBounds (p : Profile) (k : Registered.Public) (l : Layout p k)
    (inside : k.indexValue < k.count) :
    ConnAt.tableOffset + k.indexValue * ConnAt.stride + 104 ≤ k.size := by
  have room := l.tableFits
  simp only [ConnAt.stride] at room ⊢
  omega

private theorem reached_length (p : Profile) (k : Registered.Public) (off width : Nat)
    (h : (off, width) ∈ reached p k) (lo : (path p).lengthFail < off) (hi : off < (path p).miss) :
    k.lengthValue = 8#64 := by
  apply Classical.byContradiction
  intro hn
  have reachedBranch := (List.mem_filter.mp (show (off, width) ∈ (sites p).filter _ from h)).2
  simp [missAt, hn, Nat.not_le_of_lt lo, Nat.not_le_of_lt hi] at reachedBranch

private theorem reached_slot (p : Profile) (k : Registered.Public) (off width : Nat)
    (h : (off, width) ∈ reached p k) (lo : (path p).indexFail < off) (hi : off < (path p).miss) :
    k.indexValue < k.count := by
  have lenBefore : (path p).lengthFail ≤ (path p).indexFail := by cases p <;> decide
  have len := reached_length p k off width h (by omega) hi
  apply Classical.byContradiction
  intro hn
  have reachedBranch := (List.mem_filter.mp (show (off, width) ∈ (sites p).filter _ from h)).2
  have bad : k.count ≤ k.indexValue := by omega
  simp [missAt, len, bad, Nat.not_le_of_lt lo, Nat.not_le_of_lt hi] at reachedBranch

private theorem bounded_fetch (p : Profile) (k : Registered.Public) (l : Layout p k)
    (off width : Nat) (site : (off, width) ∈ sites p) (e : Event)
    (he : e ∈ fetches p k off width) : e.kind = .fetch ∧ Fits ⟨k.entry, fetchExtent p⟩ e := by
  have bounds : off + width ≤ fetchExtent p ∧ 0 < width := by
    have all : (sites p).all (fun (i, w) => decide (i + w ≤ fetchExtent p ∧ 0 < w)) = true := by
      cases p <;> decide
    exact of_decide_eq_true (List.all_eq_true.mp all _ site)
  unfold fetches at he
  split at he
  · rename_i hp
    subst p
    have extra : off + 4 ≤ fetchExtent .linuxRV := by
      exact of_decide_eq_true (List.all_eq_true.mp
        (show (sites .linuxRV).all (fun (i, _) => decide (i + 4 ≤ fetchExtent .linuxRV)) = true by decide)
        _ site)
    dsimp only at he
    by_cases aligned : (k.entry + BitVec.ofNat 64 off).toNat % 4 = 0
    · rw [if_pos aligned] at he
      obtain rfl := List.mem_singleton.mp he
      exact ⟨rfl, offset_fits _ _ _ _ l.codeExtent extra (by decide)⟩
    · rw [if_neg aligned] at he
      split at he
      · obtain rfl := List.mem_singleton.mp he
        exact ⟨rfl, offset_fits _ _ _ _ l.codeExtent (by omega) (by decide)⟩
      · rcases List.mem_cons.mp he with rfl | h
        · exact ⟨rfl, offset_fits _ _ _ _ l.codeExtent (by omega) (by decide)⟩
        · obtain rfl := List.mem_singleton.mp h
          refine ⟨rfl, ?_⟩
          simpa only [BitVec.add_assoc, BitVec.ofNat_add] using
            (offset_fits _ _ (off + 2) 2 (kind := .fetch) l.codeExtent (by omega) (by decide))
  · obtain rfl := List.mem_singleton.mp he
    exact ⟨rfl, offset_fits _ _ _ _ l.codeExtent bounds.1 bounds.2⟩

private theorem bounded_data (p : Profile) (k : Registered.Public) (l : Layout p k)
    (offset : k.offset = BitVec.ofNat 64 (ConnAt.tableOffset + k.indexValue * ConnAt.stride))
    (off width : Nat) (reaches : (off, width) ∈ reached p k) (e : Event)
    (he : e ∈ accesses (data p k off)) :
    match e.kind with
    | .fetch => False
    | .write => Fits ⟨k.output, 8⟩ e
    | .read => Fits ⟨k.length, 8⟩ e ∨
      (k.lengthValue = 8 ∧ Fits ⟨k.cid, 8⟩ e) ∨
      Fits ⟨k.node, k.size⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e := by
  have hl := reached_length p k off width reaches
  have hs := reached_slot p k off width reaches
  have header := l.headerFits
  have lenFit : Fits ⟨k.length, 8⟩ ⟨.read, k.length, 8⟩ := by
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have outFit : Fits ⟨k.output, 8⟩ ⟨.write, k.output, 8⟩ := by
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have cidAtStart8 : Fits ⟨k.cid, 8⟩ ⟨.read, k.cid, 8⟩ :=
    ⟨Nat.le_refl _, Nat.le_refl _⟩
  have cidAtStart1 : Fits ⟨k.cid, 8⟩ ⟨.read, k.cid, 1⟩ :=
    ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : 1 ≤ 8) _⟩
  have nodeFit (i n : Nat) (range : i + n ≤ ConnAt.tableOffset) (positive : 0 < n) :=
    offset_fits k.node k.size i n (kind := .read) l.nodeExtent (Nat.le_trans range header) positive
  have cidFit (i n : Nat) (len : k.lengthValue = 8) (range : i + n ≤ 8) (positive : 0 < n) :=
    offset_fits k.cid 8 i n (kind := .read) (l.cidExtent len) range positive
  have slotFit (i n : Nat) (valid : k.indexValue < k.count) (range : i + n ≤ 104)
      (positive : 0 < n) : Fits ⟨k.node, k.size⟩ ⟨.read, k.node + k.offset + BitVec.ofNat 64 i, n⟩ := by
    have room := slotBounds p k l valid
    rw [offset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_fits _ _ _ _ l.nodeExtent (by omega) positive
  cases p <;> simp only [data] at he <;> split at he
  all_goals simp [accesses] at he
  all_goals subst e
  all_goals first
    | exact Or.inl lenFit
    | exact outFit
    | exact Or.inr (Or.inr (Or.inl (nodeFit 920 8 (by decide) (by decide))))
    | exact Or.inr (Or.inr (Or.inl (nodeFit 912 8 (by decide) (by decide))))
    | exact Or.inr (Or.inl ⟨hl (by decide) (by decide), cidAtStart8⟩)
    | exact Or.inr (Or.inl ⟨hl (by decide) (by decide), cidAtStart1⟩)
    | have hlen := hl (by decide) (by decide)
      exact Or.inr (Or.inl ⟨hlen, by simpa using (cidFit _ _ hlen (by decide) (by decide))⟩)
    | have valid := hs (by decide) (by decide)
      exact Or.inr (Or.inr (Or.inl (slotFit _ _ valid (by decide) (by decide))))
    | exact Or.inr (Or.inr (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))

theorem footprint_from_layout (p : Profile) (k : Registered.Public) (l : Layout p k)
    (offset : k.offset = BitVec.ofNat 64 (ConnAt.tableOffset + k.indexValue * ConnAt.stride)) :
    Footprint p k := by
  intro e he
  obtain ⟨⟨off, width⟩, reachedSite, seen⟩ := List.mem_flatMap.mp he
  simp only [List.mem_append, List.mem_singleton, List.mem_map, Observation.access.injEq,
    reduceCtorEq, or_false] at seen
  obtain ⟨_, member, rfl⟩ := seen
  rcases member with fetch | data
  · obtain ⟨kind, fit⟩ := bounded_fetch p k l off width (List.mem_filter.mp reachedSite).1 _ fetch
    simpa only [kind] using fit
  · have fits := bounded_data p k l offset off width reachedSite _ data
    rcases observedData_kind _ _ _ _ data with read | write
    · simpa only [read] using fits
    · simpa only [write] using fits

theorem equal_from_fetched (m : Machine p)
    (run : ∀ load s, m.admitted load s →
      ∃ t, m.fetched load s (trace p (m.publicKey load s)) t ∧
        m.Output s t ∧ m.returned load s t ∧ m.status t = some 0)
    (unique : ∀ load s left right a b, m.fetched load s left a → m.fetched load s right b →
      a = b ∧ left = right)
    (bounded : ∀ load s, m.admitted load s → Footprint p (m.publicKey load s)) :
    Equal m.Requirements := by
  have specs : m.All (fun load s events t =>
      m.Output s t ∧ m.returned load s t ∧ m.status t = some 0 ∧
      events = trace p (m.publicKey load s)) := by
    intro load s events t h actual
    obtain ⟨result, fetched, out, ret, status⟩ := run load s h
    obtain ⟨rfl, rfl⟩ := unique load s _ _ t result actual fetched
    exact ⟨out, ret, status, rfl⟩
  unfold Machine.Requirements
  apply equal_of_evidence
  · exact direct_target_after_slide p
  · exact fun load s events t h actual => (specs load s events t h actual).2.2.1
  · intro load s events t h actual
    rw [(specs load s events t h actual).2.2.1]
    decide
  · exact fun load s events t h actual => (specs load s events t h actual).1
  · intro load s events t h actual v same i hi
    rw [← same]
    exact (specs load s events t h actual).1.2.2 i hi
  · intro load s events t h actual failed
    exact (failed (specs load s events t h actual).2.2.1).elim
  · intro load s events t h actual
    obtain ⟨out, _, status, _⟩ := specs load s events t h actual
    exact ⟨status, out⟩
  · exact fun load s _ _ h _ => bounded load s h
  · exact fun load s events t h actual => (specs load s events t h actual).2.1
  · constructor
    · intro load s h
      obtain ⟨t, fetched, _⟩ := run load s h
      exact ⟨t, fetched⟩
    · intro load s events t h actual
      rw [(specs load s events t h actual).2.2.2]
      simp only [trace, List.length_map, reached, List.length_filter_le]
  · exact ⟨fun load s events t h actual => (specs load s events t h actual).2.2.2,
      fun _ _ _ same => congrArg _ same⟩
  · intro load s events t h actual
    obtain ⟨out, _, status, _⟩ := specs load s events t h actual
    exact ⟨status, out⟩
  · exact fun _ _ _ _ _ same => congrArg _ same
  · intro load s _ _ _ _ e event
    obtain ⟨⟨off, _⟩, _, member⟩ := List.mem_flatMap.mp event
    exact observedData_kind p (m.publicKey load s) off e member

end Quic.ConnFind.Registered
