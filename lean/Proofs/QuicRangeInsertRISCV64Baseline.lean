import Proofs.RISCV64ResidentWord
import Expected.QuicRangeInsertRISCV64Baseline
import Proofs.QuicRangeInsertRISCV64Call
import Proofs.QuicRangeInsertRISCV64Bytes
import Proofs.QuicPut24Contract

noncomputable section
namespace Quic.RangeInsert.RISCV64

open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load direct_target_after_slide)

private theorem trace_det {c : RunContext} {events : List Event} {s t u : RAMMachine}
    (run : Traced c events s t) (other : Traced c events s u) : t = u := by
  induction run generalizing u with
  | nil => cases other; rfl
  | next _ _ _ step _ ih =>
    cases other with
    | next _ _ _ retired tail =>
      have e := step.symm.trans retired
      injection e with _ same
      cases same
      exact ih tail

theorem word_within {r : Region} {off : Nat} (fits : r.Valid) (bound : off + 8 ≤ r.size) :
    withinWord r (r.base + BitVec.ofNat 64 off) := by
  intro k hk
  rcases r with ⟨base, size⟩
  change off + 8 ≤ size at bound
  simp only [Region.Valid] at fits
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  have offFits : off < 2^64 := by omega
  have kFits : k < 2^64 := by omega
  rw [Nat.mod_eq_of_lt offFits, Nat.mod_eq_of_lt kFits]
  rw [Nat.mod_eq_of_lt (show base.toNat + off < 2^64 by omega)]
  rw [Nat.mod_eq_of_lt (show base.toNat + off + k < 2^64 by omega)]
  omega

theorem word_base {r : Region} (fits : r.Valid) (bound : 8 ≤ r.size) : withinWord r r.base := by
  simpa using word_within (off := 0) fits bound

theorem word_counter {s : BitVec 64} (fits : (Region.mk s spaceSize).Valid) :
    withinWord ⟨s, spaceSize⟩ (s + 72) := word_within (off := 72) fits (by change 72 + 8 ≤ 496; decide)

theorem word_slot {s : BitVec 64} {i half : Nat}
    (fits : (Region.mk s spaceSize).Valid) (slot : i < 12) (part : half ≤ 8) :
    withinWord ⟨s, spaceSize⟩ (s + 80 + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 half) := by
  have h := word_within (off := 80 + 16 * i + half) fits (by change 80 + 16 * i + half + 8 ≤ 496; omega)
  rw [BitVec.ofNat_add, BitVec.ofNat_add] at h
  simpa [BitVec.add_assoc] using h

theorem preceding_low (s : BitVec 64) (i : Nat) :
    s + 80 + BitVec.ofNat 64 (16*(i + 1)) - 16 = s + 80 + BitVec.ofNat 64 (16 * i) := by
  rw [Nat.mul_add, BitVec.ofNat_add]
  bv_omega

theorem preceding_high (s : BitVec 64) (i : Nat) :
    s + 80 + BitVec.ofNat 64 (16*(i + 1)) - 8 = s + 80 + BitVec.ofNat 64 (16 * i) + 8 := by
  rw [Nat.mul_add, BitVec.ofNat_add]
  bv_omega

private theorem ordinary_event (c : RunContext) (site : Nat) (member : site ∈ sites) (data : Option Access) :
    (event c site data).pc ∈ ordinary c.base :=
  List.mem_map_of_mem member

private theorem entryCases (c : RunContext) (P : Event → Prop)
    (prefixEvents : ∀ e ∈ [event c 0 (some (.read (c.space+72))), event c 2 (some (.read c.indexPtr)),
      event c 4, event c 6], P e)
    (rej : ∀ e ∈ rejectTrace c, P e)
    (drop : ∀ e ∈ discardTrace c, P e)
    (plain : ∀ off ∈ [10,14,18,22,26,30], P (event c off))
    (pn : P (event c 24 (some (.read c.pnPtr)))) :
    ∀ e ∈ entryTrace c, P e := by
  intro e h
  unfold entryTrace at h
  rw [List.mem_append] at h
  rcases h with h | h
  · exact prefixEvents e h
  split at h
  · exact rej e h
  · rw [List.mem_cons] at h
    rcases h with rfl | h
    · exact plain _ (by decide)
    split at h
    · exact rej e h
    · rw [List.mem_cons] at h
      rcases h with rfl | h
      · exact plain _ (by decide)
      split at h
      · exact drop e h
      · rw [List.mem_append, List.mem_append] at h
        rcases h with (h | h) | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          subst e
          exact plain _ (by decide)
        · split at h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            subst e
            exact plain _ (by decide)
          · exact False.elim (List.not_mem_nil h)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl
          · exact pn
          · exact plain _ (by decide)
          · exact plain _ (by decide)

private theorem entryOrdinary (c : RunContext) (e : Event) (h : e ∈ entryTrace c) :
    e.pc ∈ ordinary c.base := by
  apply entryCases c (fun e => e.pc ∈ ordinary c.base) _ _ _ _ _ e h
  · intro e mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact ordinary_event _ _ (by decide) _
  · intro e mem
    simp only [rejectTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact ordinary_event _ _ (by decide) _
  · intro e mem
    simp only [discardTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact ordinary_event _ _ (by decide) _
  · intro off mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ordinary_event _ _ (by decide) _
  · exact ordinary_event _ _ (by decide) _

private theorem iterationOrdinary (c : RunContext) (cursor : Nat) (e : Event) (h : e ∈ iterationTrace c cursor) :
    e.pc ∈ ordinary c.base := by
  simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ordinary_event _ _ (by decide) _

private theorem exitOrdinary (c : RunContext) (i : Nat) (e : Event) (h : e ∈ exitTrace c i) :
    e.pc ∈ ordinary c.base := by
  simp only [exitTrace, discardTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ordinary_event _ _ (by decide) _

private theorem loopOrdinary (c : RunContext) (cursor fuel : Nat) (e : Event)
    (h : e ∈ loopTrace c cursor fuel) : e.pc ∈ ordinary c.base := by
  induction fuel generalizing cursor with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ fuel ih =>
    rw [loopTrace, List.mem_append] at h
    exact h.elim (iterationOrdinary c _ e) (ih _)

private theorem callOrdinary (c : RunContext) (e : Event)
    (h : e ∈ callTrace c) : e.pc ∈ ordinary c.base := by
  unfold callTrace at h
  dsimp only at h
  split at h
  · simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact entryOrdinary _ _ h
    · exact loopOrdinary _ _ _ _ h
    · exact exitOrdinary _ _ _ h
  · exact entryOrdinary _ _ h

private theorem actionsEmpty (base : BitVec 64) (es : List Event)
    (h : ∀ e ∈ es, e.pc ∈ ordinary base) : actions base es = [] := by
  induction es with
  | nil => rfl
  | cons first rest ih =>
    have hf := h first (by simp)
    have ht := ih (fun e member => h e (List.mem_cons_of_mem _ member))
    simp only [actions, List.filterMap_cons, if_pos hf] at ⊢
    exact ht

private theorem dataEntry (a : Invocation)
    (fits : (Region.mk a.context.space spaceSize).Valid)
    (idx : (Region.mk a.context.indexPtr 8).Valid) (pn : (Region.mk a.context.pnPtr 8).Valid)
    (e : Event) (h : e ∈ entryTrace a.context) : permitted a e := by
  apply entryCases a.context (permitted a) _ _ _ _ _ e h
  · intro e member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact Or.inl (word_counter fits)
    · exact Or.inr (Or.inl (word_base idx (by change 8 ≤ 8; decide)))
    · trivial
    · trivial
  · intro e member
    simp only [rejectTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> trivial
  · intro e member
    simp only [discardTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> trivial
  · intro off _
    trivial
  · exact Or.inr (Or.inr (word_base pn (by change 8 ≤ 8; decide)))

private theorem dataIteration (a : Invocation)
    (fits : (Region.mk a.context.space spaceSize).Valid)
    (cursor : Nat) (cap : cursor < 12) (positive : 0 < cursor)
    (e : Event) (h : e ∈ iterationTrace a.context cursor) : permitted a e := by
  have previous : cursor - 1 + 1 = cursor := by omega
  have lowRead : withinWord ⟨a.context.space, spaceSize⟩ (slotAddr a.context.space cursor - 16) := by
    unfold slotAddr
    rw [← previous, preceding_low]
    simpa using word_slot (i := cursor - 1) (half := 0) fits (by omega) (by decide)
  have highRead : withinWord ⟨a.context.space, spaceSize⟩ (slotAddr a.context.space cursor - 8) := by
    unfold slotAddr
    rw [← previous, preceding_high]
    exact word_slot (i := cursor - 1) (half := 8) fits (by omega) (by decide)
  have lowWrite : withinWord ⟨a.context.space, spaceSize⟩ (slotAddr a.context.space cursor) := by
    simpa [slotAddr] using word_slot (half := 0) fits cap (by decide)
  have highWrite : withinWord ⟨a.context.space, spaceSize⟩ (slotAddr a.context.space cursor + 8) :=
    word_slot (half := 8) fits cap (by decide)
  simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact trivial | exact Or.inl lowRead | exact Or.inl highRead | exact lowWrite | exact highWrite

private theorem dataLoop (a : Invocation)
    (fits : (Region.mk a.context.space spaceSize).Valid)
    (cursor fuel : Nat) (cap : cursor < 12) (enough : fuel ≤ cursor) (e : Event)
    (h : e ∈ loopTrace a.context cursor fuel) : permitted a e := by
  induction fuel generalizing cursor with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ fuel ih =>
    rw [loopTrace, List.mem_append] at h
    exact h.elim (dataIteration a fits cursor cap (by omega) e) (ih _ (by omega) (by omega))

private theorem dataExit (a : Invocation) (fits : (Region.mk a.context.space spaceSize).Valid)
    (i : Nat) (cap : i < 12) (e : Event)
    (h : e ∈ exitTrace a.context i) : permitted a e := by
  have count := word_counter fits
  have low : withinWord ⟨a.context.space, spaceSize⟩ (slotAddr a.context.space i) := by
    simpa [slotAddr] using word_slot (half := 0) fits cap (by decide)
  have high : withinWord ⟨a.context.space, spaceSize⟩ (slotAddr a.context.space i + 8) :=
    word_slot (half := 8) fits cap (by decide)
  simp only [exitTrace, discardTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact trivial | exact low | exact high | exact count


private theorem dataCall : DataBounds := by
  intro load a t en _ e h
  have fits := en.linear.virtualFits
  have initial := dataEntry a fits en.indexExtent en.pnExtent e
  unfold callTrace at h
  dsimp only at h
  split at h
  · rename_i valid
    have cap : cursorStart a.context < 12 :=
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact initial h
    · exact dataLoop a fits _ _ cap (Nat.sub_le _ _) e h
    · exact dataExit a fits _ valid.2.2 e h
  · exact initial h

private theorem sameTrace : PublicTrace := by
  intro load other a b en e2 key
  have baseLoad := congrArg Public.base key
  have space := congrArg Public.space key
  have idx := congrArg Public.indexPtr key
  have pn := congrArg Public.pnPtr key
  have n := congrArg Public.count key
  have i := congrArg Public.index key
  simp only [publicKey] at baseLoad space idx pn n i
  have base := en.base.trans (baseLoad.trans e2.base.symm)
  have loop : ∀ cursor fuel, loopTrace a.context cursor fuel = loopTrace b.context cursor fuel := by
    intro cursor fuel
    induction fuel generalizing cursor with
    | zero => rfl
    | succ fuel ih =>
      simp only [loopTrace, iterationTrace, event, RunContext.addr, base, space, ih]
  simp only [callTrace, cursorStart, entryTrace, exitTrace, rejectTrace, discardTrace,
    event, RunContext.addr, base, space, idx, pn, n, i, loop]

private theorem writtenSpec {s : Invocation} {a : Nat} (touch : Changed (address s) (countNat s) (indexNat s) a) :
    memoryAfter (bytes s.context.initial) (address s) (countNat s) (indexNat s) (packetValue s) a = writtenByte s a := by
  obtain ⟨valid, retain, written⟩ := touch
  unfold memoryAfter writtenByte
  rw [if_pos ⟨valid, retain⟩]
  rcases written with field | slot
  · rw [if_pos field, if_pos field.2]
  · have outside : ¬ a < address s + countOffset + 8 := by
      unfold slotAddress at slot
      unfold countOffset
      omega
    rw [if_neg (fun c => outside c.2), if_neg outside]
    by_cases newSlot : a < slotAddress (address s) (indexNat s + 1)
    · rw [if_pos ⟨slot.1, newSlot⟩, if_pos newSlot]
    · have later : slotAddress (address s) (indexNat s + 1) ≤ a := by omega
      rw [if_neg (fun c => newSlot c.2), if_pos ⟨later, slot.2⟩, if_neg newSlot]


theorem linux_equal : LinuxExpected := by
  have statusAndReturn : Executions fun load a t =>
      statusWord t = (status (countNat a) (indexNat a)).toBitVec ∧
      t.regs.get? .PC = some (continuation load) ∧ t.regs.get? .x1 = some (continuation load) ∧
      ResidentFrame a.context.footprint a.context.initial t := by
    intro load a t en run
    obtain ⟨u, actual, _, ret, _⟩ := call a.context a.inputs en.core
    cases trace_det run actual
    have keep := ret.live.1 .x1 (by simp [ScratchRegister])
    refine ⟨?_, ret.pc.trans (congrArg some en.returnReg), ?_, ret.live⟩
    · unfold statusWord
      rw [ret.result]
      rfl
    · exact keep.symm.trans (en.core.regs.link.trans (congrArg some en.returnReg))
  have refines : Refines := by
    intro load a t en run
    obtain ⟨u, actual, _, _, mem⟩ := call a.context a.inputs en.core
    cases trace_det run actual
    have eq : bytes t = bytes (callRAM a.context) := by
      unfold bytes
      rw [mem]
    exact eq.trans (byte_bridge a.context en.linear)
  have rollback : Rollback := by
    intro load s t en run failed
    have h := (statusAndReturn load s t en run).1
    have no : ¬ valid (countNat s) (indexNat s) := by
      intro yes
      apply failed
      simpa [status, if_pos yes] using h
    rw [refines load s t en run]
    funext a
    exact if_neg (fun valid => no valid.1)
  have frameExact : Frame := by
    intro load s t en run a
    have clauses := Quic.RangeInsert.frame (bytes s.context.initial) (address s) (countNat s) (indexNat s) (packetValue s) a
    refine ⟨clauses.1, fun outside => ?_⟩
    rw [refines load s t en run]
    exact clauses.2 outside
  have independent : (requirements).priorContentsIndependent := by
    intro load s t en run a touch
    rw [refines load s t en run]
    exact writtenSpec touch
  have enough : (requirements).sufficientCapacity := by
    intro load s t en run
    rw [(statusAndReturn load s t en run).1]
    unfold status
    change (if valid (countNat s) (indexNat s) then (0 : UInt64) else 2).toBitVec = _
    by_cases ok : countNat s ≤ 12 ∧ indexNat s ≤ countNat s
    · rw [if_pos ok, if_pos (show valid (countNat s) (indexNat s) from ok)]
      rfl
    · rw [if_neg ok, if_neg (show ¬ valid (countNat s) (indexNat s) from ok)]
      rfl
  have bounded : Bounded := by
    constructor
    · intro load s en
      obtain ⟨t, run, _⟩ := call s.context s.inputs en.core
      exact ⟨t, run⟩
    · intro load s t en run
      exact (call s.context s.inputs en.core).choose_spec.2.1
  have internal : Internal := by
    intro load s t en run
    exact actionsEmpty _ _ (callOrdinary s.context)
  have trace := sameTrace
  have dataExact := dataCall
  have time : PublicTime := by
    intro load other s u en e2 key charge cost
    rw [trace load other s u en e2 key]
  exact {
    referenceStatus := fun load s t en run => (statusAndReturn load s t en run).1
    sufficientCapacity := enough
    referenceOutput := refines
    priorContentsIndependent := independent
    rollback := rollback
    commitPropagation := ⟨rollback, refines⟩
    memoryBounds := ⟨frameExact, dataExact⟩
    resourceOwnership := ⟨⟨frameExact, dataExact⟩, internal⟩
    lifetime := ⟨bounded, internal⟩
    noBorrowedPendingAccess := internal
    cancellationSafety := internal
    noDoubleRelease := internal
    transferredObligations := internal
    calleePreconditions := internal
    callingConvention := ⟨direct_target_after_slide .linuxRV, fun load s t en run => (statusAndReturn load s t en run).2⟩
    concurrency := ⟨⟨frameExact, dataExact⟩, internal⟩
    memoryOrdering := internal
    terminationAndBounds := bounded
    progressAssumptions := ⟨bounded, internal⟩
    confidentialityClassification := ⟨refines, frameExact⟩
    publicControlAndAddresses := trace
    callerConfidentialityObligations := trace
    timingModel := time
    permittedDisclosure := ⟨refines, frameExact⟩
    otherTimingClaims := time
    interactionReference := internal
    effectPaths := ⟨rollback, internal⟩
    queuedOwnership := internal
    integrationClaims := internal }


end Quic.RangeInsert.RISCV64
