import Expected.QuicRangeInsertARM64Baseline
import Proofs.QuicRangeInsertARM64Call
import Proofs.QuicRangeInsertARM64Bytes
import Proofs.QuicPut24Contract

namespace Quic.RangeInsert.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load direct_target_after_slide)

private theorem step_det {base : Word} {s t u : State}
    (step : Step (program base) s t) (other : Step (program base) s u) : t = u := by
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other
  all_goals simp_all
  all_goals congr

private theorem trace_det {base : BitVec 64} {events : List Event} {s t u : State}
    (run : Traced base events s t) (other : Traced base events s u) : t = u := by
  induction run generalizing u with
  | nil => cases other; rfl
  | next _ _ step _ ih =>
    cases other with
    | next _ _ step' rest =>
      cases step_det step step'
      exact ih rest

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

theorem word_counter {s : Address} (fits : (Region.mk s spaceSize).Valid) :
    withinWord ⟨s, spaceSize⟩ (s+72) := word_within (off := 72) fits (by change 72 + 8 ≤ 496; decide)

theorem word_slot {s : Address} {i half : Nat}
    (fits : (Region.mk s spaceSize).Valid) (slot : i < 12) (part : half ≤ 8) :
    withinWord ⟨s, spaceSize⟩ (s + 80 + BitVec.ofNat 64 (16*i) + BitVec.ofNat 64 half) := by
  have h := word_within (off := 80 + 16*i + half) fits (by change 80 + 16*i + half + 8 ≤ 496; omega)
  rw [BitVec.ofNat_add, BitVec.ofNat_add] at h
  simpa [BitVec.add_assoc] using h

theorem preceding_low (s : Address) (i : Nat) :
    s + 80 + BitVec.ofNat 64 (16*(i+1)) - 16 = s + 80 + BitVec.ofNat 64 (16*i) := by
  rw [Nat.mul_add, BitVec.ofNat_add]
  bv_omega

theorem preceding_high (s : Address) (i : Nat) :
    s + 80 + BitVec.ofNat 64 (16*(i+1)) - 8 = s + 80 + BitVec.ofNat 64 (16*i) + 8 := by
  rw [Nat.mul_add, BitVec.ofNat_add]
  bv_omega

private theorem ordinary_event (base : Word) (site : Nat) (bound : site < 32) (data : Option Access) :
    (event base site data).pc ∈ ordinary base := by
  change base + BitVec.ofNat 64 (4 * site) ∈ _
  rw [Nat.mul_comm]
  exact List.mem_map_of_mem (f := fun n => base + BitVec.ofNat 64 (n * 4)) (List.mem_range.mpr bound)

private theorem entryOrdinary (base : Word) (s : State) (e : Event) (h : e ∈ entryTrace base s) :
    e.pc ∈ ordinary base := by
  unfold entryTrace at h
  by_cases a : 12 < (entryCount s).toNat
  · simp only [if_pos a, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ordinary_event _ _ (by decide) _
  · by_cases b : (entryCount s).toNat < (entryIndex s).toNat
    · simp only [if_neg a, if_pos b, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ordinary_event _ _ (by decide) _
    · by_cases c : (entryIndex s).toNat = 12
      · simp only [if_neg a, if_neg b, if_pos c, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ordinary_event _ _ (by decide) _
      · by_cases d : (entryCount s).toNat < 12
        · simp only [if_neg a, if_neg b, if_neg c, if_pos d, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ordinary_event _ _ (by decide) _
        · simp only [if_neg a, if_neg b, if_neg c, if_neg d, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ordinary_event _ _ (by decide) _

private theorem iterationOrdinary (base dest : Word) (e : Event) (h : e ∈ iterationTrace base dest) :
    e.pc ∈ ordinary base := by
  simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ordinary_event _ _ (by decide) _

private theorem exitOrdinary (base dest space : Word) (e : Event) (h : e ∈ exitTrace base dest space) :
    e.pc ∈ ordinary base := by
  simp only [exitTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ordinary_event _ _ (by decide) _

private theorem loopOrdinary (base space : Word) (cursor fuel : Nat) (e : Event)
    (h : e ∈ loopTrace base space cursor fuel) : e.pc ∈ ordinary base := by
  induction fuel generalizing cursor with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ fuel ih =>
    rw [loopTrace, List.mem_append] at h
    exact h.elim (iterationOrdinary base _ e) (ih _)

private theorem callOrdinary (base : Word) (s : State) (e : Event)
    (h : e ∈ callTrace base s) : e.pc ∈ ordinary base := by
  unfold callTrace at h
  split at h
  · simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact entryOrdinary _ _ _ h
    · exact loopOrdinary _ _ _ _ _ h
    · exact exitOrdinary _ _ _ _ h
  · exact entryOrdinary _ _ _ h

private theorem actionsEmpty (base : Word) (es : List Event)
    (h : ∀ e ∈ es, e.pc ∈ ordinary base) : actions base es = [] := by
  induction es with
  | nil => rfl
  | cons first rest ih =>
    have hf := h first (by simp)
    have ht := ih (fun e member => h e (List.mem_cons_of_mem _ member))
    simp only [actions, List.filterMap_cons, if_pos hf] at ⊢
    exact ht

private theorem dataEntry (base : Word) (s : State)
    (fits : (Region.mk (w s 0) spaceSize).Valid)
    (idx : (Region.mk (w s 1) 8).Valid) (pn : (Region.mk (w s 2) 8).Valid)
    (e : Event) (h : e ∈ entryTrace base s) : permitted s e := by
  have count := word_counter fits
  have index := word_base idx (by change 8 ≤ 8; decide)
  have packet := word_base pn (by change 8 ≤ 8; decide)
  unfold entryTrace at h
  by_cases a : 12 < (entryCount s).toNat
  · simp only [if_pos a, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact trivial | exact Or.inl count | exact Or.inr (Or.inl index) | exact Or.inr (Or.inr packet)
  · by_cases b : (entryCount s).toNat < (entryIndex s).toNat
    · simp only [if_neg a, if_pos b, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact trivial | exact Or.inl count | exact Or.inr (Or.inl index) | exact Or.inr (Or.inr packet)
    · by_cases c : (entryIndex s).toNat = 12
      · simp only [if_neg a, if_neg b, if_pos c, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact trivial | exact Or.inl count | exact Or.inr (Or.inl index) | exact Or.inr (Or.inr packet)
      · by_cases d : (entryCount s).toNat < 12
        · simp only [if_neg a, if_neg b, if_neg c, if_pos d, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact trivial | exact Or.inl count | exact Or.inr (Or.inl index) | exact Or.inr (Or.inr packet)
        · simp only [if_neg a, if_neg b, if_neg c, if_neg d, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact trivial | exact Or.inl count | exact Or.inr (Or.inl index) | exact Or.inr (Or.inr packet)

private theorem dataIteration (base : Word) (s : State)
    (fits : (Region.mk (w s 0) spaceSize).Valid)
    (cursor : Nat) (cap : cursor < 12) (positive : 0 < cursor)
    (e : Event) (h : e ∈ iterationTrace base (rangeAddr (w s 0) cursor)) : permitted s e := by
  have previous : cursor - 1 + 1 = cursor := by omega
  have lowRead : withinWord ⟨w s 0, spaceSize⟩ (rangeAddr (w s 0) cursor - 16) := by
    unfold rangeAddr
    rw [← previous, preceding_low]
    simpa using word_slot (i := cursor - 1) (half := 0) fits (by omega) (by decide)
  have highRead : withinWord ⟨w s 0, spaceSize⟩ (rangeAddr (w s 0) cursor - 8) := by
    unfold rangeAddr
    rw [← previous, preceding_high]
    exact word_slot (i := cursor - 1) (half := 8) fits (by omega) (by decide)
  have lowWrite : withinWord ⟨w s 0, spaceSize⟩ (rangeAddr (w s 0) cursor) := by
    simpa [rangeAddr] using word_slot (half := 0) fits cap (by decide)
  have highWrite : withinWord ⟨w s 0, spaceSize⟩ (rangeAddr (w s 0) cursor + 8) :=
    word_slot (half := 8) fits cap (by decide)
  simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact trivial | exact Or.inl lowRead | exact Or.inl highRead | exact lowWrite | exact highWrite

private theorem dataLoop (base : Word) (s : State)
    (fits : (Region.mk (w s 0) spaceSize).Valid)
    (cursor fuel : Nat) (cap : cursor < 12) (enough : fuel ≤ cursor) (e : Event)
    (h : e ∈ loopTrace base (w s 0) cursor fuel) : permitted s e := by
  induction fuel generalizing cursor with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ fuel ih =>
    rw [loopTrace, List.mem_append] at h
    exact h.elim (dataIteration base s fits cursor cap (by omega) e) (ih _ (by omega) (by omega))

private theorem dataExit (base : Word) (s : State) (fits : (Region.mk (w s 0) spaceSize).Valid)
    (i : Nat) (cap : i < 12) (e : Event)
    (h : e ∈ exitTrace base (rangeAddr (w s 0) i) (w s 0)) : permitted s e := by
  have count := word_counter fits
  have low : withinWord ⟨w s 0, spaceSize⟩ (rangeAddr (w s 0) i) := by
    simpa [rangeAddr] using word_slot (half := 0) fits cap (by decide)
  have high : withinWord ⟨w s 0, spaceSize⟩ (rangeAddr (w s 0) i + 8) :=
    word_slot (half := 8) fits cap (by decide)
  simp only [exitTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact trivial | exact low | exact high | exact count

private theorem dataCall (os : OS) : DataBounds os := by
  intro load s t en _ e h
  let base := load.actualEntry
  have initial := dataEntry base s en.extent en.indexExtent en.pnExtent e
  unfold callTrace at h
  split at h
  · rename_i valid
    have cap : (adjustedCount s).toNat < 12 := by
      unfold adjustedCount
      split
      · assumption
      · rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
        change (entryCount s).toNat - 1 < 12
        omega
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact initial h
    · exact dataLoop base s en.extent _ _ cap (Nat.sub_le _ _) e h
    · exact dataExit base s en.extent _ valid.2.2 e h
  · exact initial h

private theorem sameTrace (os : OS) : PublicTrace os := by
  intro load other s u _ _ key
  have b := congrArg Public.base key
  have space := congrArg Public.space key
  have idx := congrArg Public.indexPtr key
  have pn := congrArg Public.pnPtr key
  have n := congrArg Public.count key
  have i := congrArg Public.index key
  simp only [publicKey] at b space idx pn n i
  simp only [callTrace, adjustedCount, entryTrace, b, space, idx, pn, n, i]

private theorem writtenSpec {s : State} {a : Nat} (touch : Changed (address s) (countNat s) (indexNat s) a) :
    memoryAfter (bytes s.mem) (address s) (countNat s) (indexNat s) (packet s) a = writtenByte s a := by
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

private theorem equal (os : OS) : Equal (requirements os) := by
  have statusAndReturn : Executions os fun load s t =>
      w t 0 = (status (countNat s) (indexNat s)).toBitVec ∧
      t.pc = continuation (os := os) load ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 9 ≤ r.toNat → t.regs.read r = s.regs.read r) := by
    intro load s t en run
    obtain ⟨u, actual, _, ret, sp, live, code, _, regs⟩ := call load.actualEntry s en.core
    cases trace_det run actual
    exact ⟨code, ret.trans en.returnReg, sp, live, regs⟩
  have refines : Refines os := by
    intro load s t en run
    obtain ⟨u, actual, _, _, _, _, _, mem, _⟩ := call load.actualEntry s en.core
    cases trace_det run actual
    rw [mem]
    exact byte_bridge s en.extent
  have rollback : Rollback os := by
    intro load s t en run failed
    have h := (statusAndReturn load s t en run).1
    have no : ¬ valid (countNat s) (indexNat s) := by
      intro yes
      apply failed
      simpa [status, if_pos yes] using h
    rw [refines load s t en run]
    funext a
    exact if_neg (fun valid => no valid.1)
  have frameExact : Frame os := by
    intro load s t en run a
    have clauses := Quic.RangeInsert.frame (bytes s.mem) (address s) (countNat s) (indexNat s) (packet s) a
    refine ⟨clauses.1, fun outside => ?_⟩
    rw [refines load s t en run]
    exact clauses.2 outside
  have independent : (requirements os).priorContentsIndependent := by
    intro load s t en run a touch
    rw [refines load s t en run]
    exact writtenSpec touch
  have enough : (requirements os).sufficientCapacity := by
    intro load s t en run
    rw [(statusAndReturn load s t en run).1]
    unfold status
    change (if entryValid s then (0 : UInt64) else 2).toBitVec = _
    split <;> rfl
  have bounded : Bounded os := by
    constructor
    · intro load s en
      obtain ⟨t, run, _⟩ := call load.actualEntry s en.core
      exact ⟨t, run⟩
    · intro load s t en run
      exact (call load.actualEntry s en.core).choose_spec.2.1
  have internal : Internal os := by
    intro load s t en run
    exact actionsEmpty _ _ (callOrdinary load.actualEntry s)
  have trace := sameTrace os
  have dataExact := dataCall os
  have time : PublicTime os := by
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
    callingConvention := ⟨direct_target_after_slide os.profile, fun load s t en run => (statusAndReturn load s t en run).2⟩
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

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.RangeInsert.ARM64
