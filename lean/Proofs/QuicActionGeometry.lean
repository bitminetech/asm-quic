import Expected.QuicActionContract
import Proofs.QuicActionReference

namespace Quic.Action.Registered

open Quic.Baseline Quic.Put24.Contract

theorem address_assoc (a : Address) (i j : Nat) :
    address (address a i) j = address a (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem address0 (a : Address) : address a 0 = a := by simp [address]

theorem addressNat {base : Address} {i : Nat} (h : base.toNat + i < 2^64) :
    (address base i).toNat = base.toNat + i := by
  have iBound : i < 2^64 := by omega
  simp [address, BitVec.toNat_add, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt iBound]

theorem addressIn {r : Region} (h : r.Valid) {i : Nat} (hi : i < r.size) :
    r.Contains (address r.base i) := by
  have hv := h
  unfold Region.Valid at hv
  unfold Region.Contains
  rw [addressNat (by omega)]
  omega

theorem addressesApart {r q : Region} (rv : r.Valid) (qv : q.Valid)
    (apart : r.Disjoint q) {i j : Nat} (hi : i < r.size) (hj : j < q.size) :
    address r.base i ≠ address q.base j := by
  intro eq
  exact apart _ (addressIn rv hi) (eq ▸ addressIn qv hj)

theorem fitsAddress {r : Region} (rv : r.Valid) {i width : Nat}
    (positive : 0 < width) (fitting : i + width ≤ r.size) :
    Fits r ⟨.write, address r.base i, width⟩ := by
  have vr := rv
  unfold Region.Valid at vr
  change r.base.toNat ≤ (address r.base i).toNat ∧
    (address r.base i).toNat + width ≤ r.base.toNat + r.size
  rw [addressNat (by omega)]
  exact ⟨by omega, by omega⟩

theorem fitsReadAt {r : Region} (rv : r.Valid) {i width : Nat}
    (positive : 0 < width) (fitting : i + width ≤ r.size) :
    Fits r ⟨.read, address r.base i, width⟩ :=
  fitsAddress rv positive fitting

theorem inBounds {r : Region} (rv : r.Valid) {x : Address} (hx : r.Contains x) :
    ∃ i < r.size, x = address r.base i := by
  unfold Region.Valid at rv
  unfold Region.Contains at hx
  refine ⟨x.toNat - r.base.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [addressNat (by omega)]
  omega

theorem offsetGe (k : Public) : listHeader ≤ k.actionOffset := Nat.le_add_right _ _

theorem expectedReads_fit {p : Profile} {image : List UInt8} {k : Public}
    (h : Geometry p image k) : ∀ e ∈ expectedReads p k, FitsRead p k e := by
  have capacity := h.admitted.1
  unfold listHeader at capacity
  intro e member
  unfold expectedReads at member
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with (m | m) | m
  · rcases m with rfl | rfl | rfl
    · exact Or.inl (fitsReadAt h.listValid (width := 8) (by decide) (by change 16 + 8 ≤ k.extent; omega))
    · left
      have e := fitsReadAt h.listValid (i := 0) (width := 8) (by decide)
        (by change 0 + 8 ≤ k.extent; omega)
      simpa [address0] using e
    · exact Or.inr (Or.inl (fitsReadAt h.inputValid (i := 8) (width := 8) (by decide) (by change 8 + 8 ≤ 16; decide)))
  · by_cases ok : k.fits
    · simp [ok] at m
      subst e
      right; left
      simpa [address0] using fitsReadAt h.inputValid (i := 0) (width := 8) (by decide) (by change 0 + 8 ≤ 16; decide)
    · simp [ok] at m
  · by_cases stack : p.stack = 8
    · simp [stack] at m
      subst e
      right; right
      simpa [address0] using fitsReadAt h.stackValid (i := 0) (width := 8) (by decide)
        (by simp [Public.stackRegion, stack])
    · simp [stack] at m

theorem expectedWrites_fit {p : Profile} {image : List UInt8} {k : Public}
    (h : Geometry p image k) : ∀ e ∈ expectedWrites k, FitsWrite k e := by
  have capacity := h.admitted.1
  unfold listHeader at capacity
  intro e member
  by_cases ok : k.fits
  · simp only [expectedWrites, if_pos ok, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with ⟨j, hj, rfl⟩ | rfl | rfl
    · exact Or.inl (fitsAddress h.listValid (width := 8) (by decide) (by
        change k.actionOffset + 8 * j + 8 ≤ k.extent
        unfold Public.fits at ok
        omega))
    · exact Or.inl (fitsAddress h.listValid (width := 8) (by decide) (by change 16 + 8 ≤ k.extent; omega))
    · right
      simpa [address0] using fitsAddress h.resultValid (i := 0) (width := 8) (by decide) (by change 0 + 8 ≤ 8; decide)
  · simp [expectedWrites, ok] at member

theorem fullyWritten {k : Public} {kind : Address} {before after : ByteMemory}
    (out : Completed k kind before after) : FullyWritten k kind after := by
  intro fits
  have eq : k.commit kind = some ⟨k.count + k.requested, k.actionOffset, k.requestValue kind⟩ :=
    append_eq_some fits
  have bounds : k.actionOffset + k.requested ≤ k.extent := fits
  have offset : 24 ≤ k.actionOffset := offsetGe k
  obtain ⟨state, output, _⟩ := out
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [state _ (by omega), eq]
    simp [stateByte, Public.requestValue, show ¬ (16 ≤ k.actionOffset + i ∧ k.actionOffset + i < 24) by omega,
      show k.actionOffset ≤ k.actionOffset + i ∧
        k.actionOffset + i < k.actionOffset + k.requested by omega, Nat.add_sub_cancel_left]
  · intro i hi
    rw [state _ (by omega), eq]
    simp [stateByte, show 16 ≤ 16 + i ∧ 16 + i < 24 by omega, Nat.add_sub_cancel_left]
  · intro i hi
    simp [output _ hi, eq, outputByte]

theorem rollbackBytes {p : Profile} {image : List UInt8} {k : Public}
    {kind : Address} {before after : ByteMemory}
    (h : Geometry p image k) (out : Completed k kind before after) (short : ¬ k.fits) :
    after = before := by
  have eq : k.commit kind = none := append_eq_none (Nat.lt_of_not_ge short)
  obtain ⟨state, output, frame⟩ := out
  funext a
  by_cases inState : k.list.Contains a
  · obtain ⟨i, hi, rfl⟩ := inBounds h.listValid inState
    simpa [eq, stateByte] using state i hi
  · by_cases inOutput : k.result.Contains a
    · obtain ⟨i, hi, rfl⟩ := inBounds h.resultValid inOutput
      simpa [eq, outputByte] using output i hi
    · exact frame a inState inOutput

structure RunFacts {p : Profile} (m : Model p) : Prop where
  geometry : ∀ l s, m.initial l s → Geometry p m.image (m.key l s)
  execution : m.Bounded
  result : m.ReferenceStatus
  output : m.ReferenceOutput
  trace : m.PublicTrace
  accesses : m.All fun l s es _ _ =>
    (∀ e ∈ es, Fits ((m.key l s).code m.image) ⟨.fetch, e.pc, e.width⟩) ∧
    reads es = expectedReads p (m.key l s) ∧ writes es = expectedWrites (m.key l s)
  noEffects : m.Interaction
  frame : m.All fun l s _ _ t => m.abi l s t

theorem loadPreserved (p : Profile) : LoadPreserved p := by
  intro l
  rw [l.callIdentity, l.entryIdentity, ← l.linkedTarget]
  ac_rfl

theorem equalOfRunFacts {p : Profile} {m : Model p} (run : RunFacts m) :
    Quic.Baseline.Equal m.Requirements := by
  have capacity : m.Capacity := by
    intro l s es effects t initial done
    rw [run.result l s es effects t initial done]
    exact append_capacity _ _ _
  have output : m.Independent := by
    intro l s es effects t initial done
    exact fullyWritten (run.output l s es effects t initial done)
  have footprint : m.Footprint := by
    intro l s es effects t initial done
    have geom := run.geometry l s initial
    obtain ⟨fetches, r, w⟩ := run.accesses l s es effects t initial done
    exact ⟨⟨fetches, r ▸ expectedReads_fit geom, w ▸ expectedWrites_fit geom⟩, r, w⟩
  have rollback : m.Rollback := by
    intro l s es effects t initial done nonzero
    have short : ¬ (m.key l s).fits :=
      fun fit => nonzero ((capacity l s es effects t initial done).mpr fit)
    exact ⟨rollbackBytes (run.geometry l s initial) (run.output l s es effects t initial done) short,
      run.noEffects l s es effects t initial done⟩
  have order : m.CommitOrder := by
    intro l s es effects t initial done
    exact ⟨(run.accesses l s es effects t initial done).2.2, capacity l s es effects t initial done⟩
  have timing : m.PublicTiming := by
    intro charge l l' s s' es es' effects effects' t t' il ir el er key
    rw [(run.trace l l' s s' es es' effects effects' t t' il ir el er key).1]
  have disclose : m.Disclosure := ⟨run.result, output, run.output, run.noEffects⟩
  exact ⟨run.result, capacity, run.output, output, rollback, order, footprint,
    ⟨footprint, run.noEffects⟩, ⟨run.execution, run.noEffects⟩, run.noEffects, run.noEffects,
    run.noEffects, run.noEffects, run.noEffects, ⟨loadPreserved p, run.frame⟩,
    ⟨footprint, run.noEffects⟩, run.noEffects, run.execution, ⟨run.execution, run.noEffects⟩,
    disclose, run.trace, run.trace, timing, disclose, timing, run.noEffects,
    ⟨rollback, run.noEffects⟩, ⟨order, run.noEffects⟩, run.noEffects⟩

end Quic.Action.Registered
