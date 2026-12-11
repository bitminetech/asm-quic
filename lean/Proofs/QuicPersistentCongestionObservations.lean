import Expected.QuicPersistentCongestionBaseline

namespace Quic.PersistentCongestion.Baseline

open Quic.CCLost (TraceEvent relativeAddress connectionSize)

private theorem conditional_sites (isa : ISA) (c d : PublicControls)
    (variance : c.fitVariance = d.fitVariance)
    (agreements : c.fitVariance = true →
      c.aboveVarianceFloor = d.aboveVarianceFloor ∧ c.firstAddFits = d.firstAddFits ∧
        (c.firstAddFits = true → c.secondAddFits = d.secondAddFits ∧
          (c.secondAddFits = true → c.doubleFits = d.doubleFits ∧
            (c.doubleFits = true → c.tripleFits = d.tripleFits ∧
              (c.tripleFits = true → c.aboveDuration = d.aboveDuration))))) :
    sites isa c = sites isa d := by
  unfold sites
  rw [← variance]
  by_cases vv : c.fitVariance = true
  · obtain ⟨floor, sum, remains⟩ := agreements vv
    simp only [if_pos vv, ← floor, ← sum]
    by_cases add : c.firstAddFits = true
    · obtain ⟨dly, remains⟩ := remains add
      simp only [if_pos add, ← dly]
      by_cases delay : c.secondAddFits = true
      · obtain ⟨dbl, remains⟩ := remains delay
        simp only [if_pos delay, ← dbl]
        by_cases double : c.doubleFits = true
        · obtain ⟨tri, remains⟩ := remains double
          simp only [if_pos double, ← tri]
          by_cases triple : c.tripleFits = true
          · simp only [if_pos triple, ← remains triple]
          · simp only [if_neg triple]
        · simp only [if_neg double]
      · simp only [if_neg delay]
    · simp only [if_neg add]
  · simp only [if_neg vv]

theorem public_trace : TraceExpected := by
  intro isa a₁ a₂ s₁ s₂ span₁ span₂ agrees
  obtain ⟨base, conn, span, stack, decisions, remains⟩ := agrees
  have pointers : a₁ = a₂ := by cases a₁; cases a₂; simp_all
  rw [trace, trace, pointers, conditional_sites isa _ _ decisions remains]

theorem public_timing : TimingExpected := by
  intro isa a₁ a₂ s₁ s₂ span₁ span₂ agrees retireCost eventCost
  rw [public_trace isa a₁ a₂ s₁ s₂ span₁ span₂ agrees]

private theorem subrange (base : Word) (size off width : Nat) (fits : off + width ≤ size) :
    contained base size (relativeAddress base off,width) := by
  intro i hi
  exact ⟨off + i, by omega, by simp [relativeAddress, BitVec.add_assoc, BitVec.ofNat_add]⟩

private def accessFits (isa : ISA) (off : Nat) : Bool :=
  decide (off + fetchWidth isa off ≤ codeSize isa) &&
    (readOffset isa off).all (fun off => decide (off + 8 ≤ connectionSize)) &&
    (writeOffset isa off).all (fun off => decide (off + 8 ≤ connectionSize))

private theorem all_ite {c : Bool} {a b : List Nat} {f : Nat → Bool} :
    (if c = true then a else b).all f = (if c = true then a.all f else b.all f) := by cases c <;> rfl

private theorem all_sites_fit (isa : ISA) (c : PublicControls) :
    (sites isa c).all (accessFits isa) = true := by
  cases isa <;> simp only [sites, List.all_append, all_ite] <;>
    simp [accessFits, fetchWidth, codeSize, readOffset, writeOffset, connectionSize]

private theorem declared_write (isa : ISA) (off : Nat) {w : Nat} (hw : writeOffset isa off = some w) :
    w = 0x8b8 ∨ w = 0x8c8 ∨ w = 0x8d8 := by
  unfold writeOffset at hw
  split at hw <;> simp_all

private theorem reads_fit (isa : ISA) (a : Addresses) (off : Nat)
    (fits : (readOffset isa off).all (fun off => decide (off + 8 ≤ connectionSize)) = true) :
    ∀ r, (eventAt isa a off).2.1 = some r → AllowedRead isa a r := by
  intro r h
  unfold eventAt at h
  dsimp only at h
  split at h
  all_goals try
    cases h
    exact Or.inr (Or.inl (by simpa [relativeAddress] using subrange a.span 8 0 8 (by decide)))
  · cases h
    exact Or.inr (Or.inr ⟨rfl, by simpa [relativeAddress] using subrange a.stack 8 0 8 (by decide)⟩)
  · cases hr : readOffset isa off with
    | none => simp [hr] at h
    | some n =>
      rw [hr] at h fits
      cases h
      exact Or.inl (subrange a.conn _ n 8 (decide_eq_true_eq.mp fits))

theorem footprint : FootprintExpected := by
  intro isa a c event present
  obtain ⟨off, member, rfl⟩ := List.mem_map.mp present
  have fits := List.all_eq_true.mp (all_sites_fit isa c) _ member
  simp only [accessFits, Bool.and_eq_true, decide_eq_true_eq] at fits
  refine ⟨⟨off, rfl, subrange a.base _ off _ fits.1.1⟩, reads_fit isa a off fits.1.2, ?_⟩
  intro out h
  change (writeOffset isa off).map _ = some out at h
  cases hw : writeOffset isa off with
  | none => simp [hw] at h
  | some w =>
    rw [hw] at h
    cases h
    refine ⟨?_, subrange a.conn _ w 8 (by simpa [hw] using fits.2)⟩
    rcases declared_write isa off hw with rfl | rfl | rfl <;> simp [DeclaredWrite, relativeAddress]

private theorem leases_are_disjoint {a b : Word} {sizeA sizeB : Nat} {address : Word}
    (apart : Quic.CCLost.Apart a sizeA b sizeB) (member : byteOf a sizeA address) :
    ¬ byteOf b sizeB address := by
  obtain ⟨i, iBound, fromA⟩ := member
  rintro ⟨j, jBound, fromB⟩
  exact apart i iBound j jBound (fromA.symm.trans fromB)

theorem leases : SeparationExpected := by
  intro isa a c apart ev member write output i byte
  have inConn := ((footprint isa a c ev member).2.2 write output).2 i byte
  exact ⟨leases_are_disjoint apart.1 inConn, leases_are_disjoint apart.2.1 inConn,
    fun hx => leases_are_disjoint (apart.2.2 hx) inConn⟩

theorem concurrency : ConcurrentExpected := by
  intro isa a c peer size apart ev member write output i byte
  exact leases_are_disjoint apart (((footprint isa a c ev member).2.2 write output).2 i byte)

theorem independent_writes : IndependenceExpected := by
  intro a s₁ s₂ span₁ span₂ compare latest
  by_cases event : s₁.duration < span₁.toNat
  · simp only [plannedWrites, if_pos event, if_pos (compare.mp event), latest]
  · simp only [plannedWrites, if_neg event, if_neg (fun h => event (compare.mpr h))]

end Quic.PersistentCongestion.Baseline
