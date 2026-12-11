import Expected.QuicRangeInsertX86Baseline
import Proofs.QuicRangeInsertX86Call
import Proofs.QuicRangeInsertX86Bytes
import Proofs.QuicPut24Contract

namespace Quic.RangeInsert.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load direct_target_after_slide)

private theorem trace_det {base : Val} {events : List Event} {s t u : Cpu}
    (run : Traced base events s t) (other : Traced base events s u) : t = u := by
  induction run generalizing u with
  | nil => cases other; rfl
  | next _ _ _ fetch _ ih =>
    cases other with
    | next _ _ _ fetched rest =>
      cases fetch.symm.trans fetched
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

private theorem ordinary_event (base : Val) (site : Nat) (member : site ∈ offsets) (data : Option Access) :
    (event base site data).pc ∈ ordinary base :=
  List.mem_map_of_mem member

private theorem entryCases (base : Val) (s : Cpu) (P : Event → Prop)
    (pre : ∀ e ∈ preloadTrace base s, P e)
    (rej : ∀ e ∈ rejectTrace base s.regs.rsp, P e)
    (drop : ∀ e ∈ discardTrace base s.regs.rsp, P e)
    (plain : ∀ off ∈ [13, 16, 18, 22, 24, 28, 30, 36], P (event base off))
    (packetLoad : P (event base 33 (some (.read s.regs.rdx)))) :
    ∀ e ∈ entryTrace base s, P e := by
  intro e h
  unfold entryTrace at h
  rw [List.mem_append] at h
  rcases h with h | h
  · exact pre e h
  split at h
  · exact rej e h
  · rw [List.mem_append] at h
    rcases h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact plain _ (by decide)
    split at h
    · exact rej e h
    · rw [List.mem_append] at h
      rcases h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> exact plain _ (by decide)
      split at h
      · exact drop e h
      · rw [List.mem_append, List.mem_append] at h
        rcases h with (h | h) | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> exact plain _ (by decide)
        · split at h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            subst e
            exact plain _ (by decide)
          · exact False.elim (List.not_mem_nil h)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact packetLoad
          · exact plain _ (by decide)

private theorem entryOrdinary (base : Val) (s : Cpu) (e : Event) (h : e ∈ entryTrace base s) :
    e.pc ∈ ordinary base := by
  apply entryCases base s (fun e => e.pc ∈ ordinary base) _ _ _ _ _ e h
  · intro e mem
    simp only [preloadTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact ordinary_event _ _ (by decide) _
  · intro e mem
    simp only [rejectTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact ordinary_event _ _ (by decide) _
  · intro e mem
    simp only [discardTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact ordinary_event _ _ (by decide) _
  · intro off mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ordinary_event _ _ (by decide) _
  · exact ordinary_event _ _ (by decide) _

private theorem iterationOrdinary (base dest : Val) (e : Event) (h : e ∈ iterationTrace base dest) :
    e.pc ∈ ordinary base := by
  simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ordinary_event _ _ (by decide) _

private theorem exitOrdinary (base dest space stack : Val) (e : Event)
    (h : e ∈ exitTrace base dest space stack) : e.pc ∈ ordinary base := by
  simp only [exitTrace, discardTrace, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ordinary_event _ _ (by decide) _

private theorem dataEntry (base : Val) (s : Cpu)
    (fits : (Region.mk s.regs.rdi spaceSize).Valid)
    (idx : (Region.mk s.regs.rsi 8).Valid) (pn : (Region.mk s.regs.rdx 8).Valid)
    (stack : (Region.mk s.regs.rsp 8).Valid) (e : Event) (h : e ∈ entryTrace base s) :
    permitted s e := by
  have count := word_counter fits
  have index := word_base idx (by change 8 ≤ 8; decide)
  have packet := word_base pn (by change 8 ≤ 8; decide)
  have ret := word_base stack (by change 8 ≤ 8; decide)
  apply entryCases base s (permitted s) _ _ _ _ _ e h
  · intro e mem
    simp only [preloadTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact Or.inl count
    · exact Or.inr (Or.inl index)
    · exact trivial
    · exact trivial
  · intro e mem
    simp only [rejectTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact trivial
    · exact Or.inr (Or.inr (Or.inr ret))
  · intro e mem
    simp only [discardTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact trivial
    · exact Or.inr (Or.inr (Or.inr ret))
  · intro _ _
    trivial
  · exact Or.inr (Or.inr (Or.inl packet))

private theorem dataIteration (base : Val) (s : Cpu)
    (fits : (Region.mk s.regs.rdi spaceSize).Valid)
    (cursor : Nat) (cap : cursor < 12) (positive : 0 < cursor)
    (e : Event) (h : e ∈ iterationTrace base (rangeAddr s.regs.rdi cursor - 80)) :
    permitted s e := by
  let dest := rangeAddr s.regs.rdi cursor
  have previous : cursor - 1 + 1 = cursor := by omega
  have lowRead : withinWord ⟨s.regs.rdi, spaceSize⟩ (dest - 80 + 64) := by
    rw [show dest - 80 + 64 = dest - 16 by bv_omega]
    unfold dest rangeAddr
    rw [← previous, preceding_low]
    simpa using word_slot (i := cursor - 1) (half := 0) fits (by omega) (by decide)
  have highRead : withinWord ⟨s.regs.rdi, spaceSize⟩ (dest - 80 + 72) := by
    rw [show dest - 80 + 72 = dest - 8 by bv_omega]
    unfold dest rangeAddr
    rw [← previous, preceding_high]
    exact word_slot (i := cursor - 1) (half := 8) fits (by omega) (by decide)
  have lowWrite : withinWord ⟨s.regs.rdi, spaceSize⟩ (dest - 80 + 80) := by
    rw [show dest - 80 + 80 = dest by bv_omega]
    simpa [dest, rangeAddr] using word_slot (i := cursor) (half := 0) fits cap (by decide)
  have highWrite : withinWord ⟨s.regs.rdi, spaceSize⟩ (dest - 80 + 88) := by
    rw [show dest - 80 + 88 = dest + 8 by bv_omega]
    exact word_slot (i := cursor) (half := 8) fits cap (by decide)
  simp only [iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact trivial | exact Or.inl lowRead | exact Or.inl highRead | exact lowWrite | exact highWrite

private theorem loopOrdinary (base space : Val) (cursor fuel : Nat) (e : Event)
    (h : e ∈ loopTrace base space cursor fuel) : e.pc ∈ ordinary base := by
  induction fuel generalizing cursor with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ fuel ih =>
    rw [loopTrace, List.mem_append] at h
    exact h.elim (iterationOrdinary base _ e) (ih _)

private theorem callOrdinary (base : Val) (s : Cpu) (e : Event)
    (h : e ∈ callTrace base s) : e.pc ∈ ordinary base := by
  unfold callTrace at h
  split at h
  · simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact entryOrdinary _ _ _ h
    · exact loopOrdinary _ _ _ _ _ h
    · exact exitOrdinary _ _ _ _ _ h
  · exact entryOrdinary _ _ _ h

private theorem actionsEmpty (base : Val) (es : List Event)
    (h : ∀ e ∈ es, e.pc ∈ ordinary base) : actions base es = [] := by
  induction es with
  | nil => rfl
  | cons first rest ih =>
    have hf := h first (by simp)
    have ht := ih (fun e member => h e (List.mem_cons_of_mem _ member))
    simp only [actions, List.filterMap_cons, if_pos hf] at ⊢
    exact ht

private theorem dataLoop (base : Val) (s : Cpu)
    (fits : (Region.mk s.regs.rdi spaceSize).Valid)
    (cursor fuel : Nat) (cap : cursor < 12) (enough : fuel ≤ cursor) (e : Event)
    (h : e ∈ loopTrace base s.regs.rdi cursor fuel) : permitted s e := by
  induction fuel generalizing cursor with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ fuel ih =>
    rw [loopTrace, List.mem_append] at h
    exact h.elim (dataIteration base s fits cursor cap (by omega) e) (ih _ (by omega) (by omega))

private theorem dataExit (base : Val) (s : Cpu) (fits : (Region.mk s.regs.rdi spaceSize).Valid)
    (stack : (Region.mk s.regs.rsp 8).Valid) (i : Nat) (cap : i < 12) (e : Event)
    (h : e ∈ exitTrace base (rangeAddr s.regs.rdi i - 80) s.regs.rdi s.regs.rsp) : permitted s e := by
  let dest := rangeAddr s.regs.rdi i
  have count := word_counter fits
  have ret := word_base stack (by change 8 ≤ 8; decide)
  have low : withinWord ⟨s.regs.rdi, spaceSize⟩ (dest - 80 + 80) := by
    rw [show dest - 80 + 80 = dest by bv_omega]
    simpa [dest, rangeAddr] using word_slot (i := i) (half := 0) fits cap (by decide)
  have high : withinWord ⟨s.regs.rdi, spaceSize⟩ (dest - 80 + 88) := by
    rw [show dest - 80 + 88 = dest + 8 by bv_omega]
    exact word_slot (i := i) (half := 8) fits cap (by decide)
  simp only [exitTrace, discardTrace, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact trivial | exact low | exact high | exact count | exact Or.inr (Or.inr (Or.inr ret))

private theorem dataCall (os : OS) : DataBounds os := by
  intro load s t en _ e h
  let base := load.actualEntry
  have initial := dataEntry base s en.extent en.indexExtent en.pnExtent en.stackExtent e
  unfold callTrace at h
  split at h
  · rename_i valid
    have cap : (insertionCursor s).toNat < 12 := by
      unfold insertionCursor
      split
      · rename_i full
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ (count s).toNat; omega)]
        change (count s).toNat - 1 < 12
        omega
      · rename_i small
        exact Nat.lt_of_le_of_ne valid.1.1 small
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact initial h
    · exact dataLoop base s en.extent _ _ cap (Nat.sub_le _ _) e h
    · exact dataExit base s en.extent en.stackExtent _ valid.2 e h
  · exact initial h

private theorem sameTrace (os : OS) : PublicTrace os := by
  intro load other s u _ _ key
  have b := congrArg Public.base key
  have space := congrArg Public.space key
  have idx := congrArg Public.indexPtr key
  have pn := congrArg Public.pnPtr key
  have n := congrArg Public.count key
  have i := congrArg Public.index key
  have sp := congrArg Public.sp key
  simp only [publicKey] at b space idx pn n i sp
  simp only [callTrace, insertionCursor, entryTrace, preloadTrace, b, space, idx, pn, n, i, sp]

private theorem writtenSpec {s : Cpu} {a : Nat} (touch : Changed (address s) (countNat s) (indexNat s) a) :
    memoryAfter (bytes s.mem) (address s) (countNat s) (indexNat s) (packetValue s) a = writtenByte s a := by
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
      t.regs.rax = (status (countNat s) (indexNat s)).toBitVec ∧
      t.rip = continuation (os := os) load ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
    intro load s t en run
    obtain ⟨u, actual, _, ret, sp, live, code, _, regs⟩ := call load.actualEntry s en.core
    cases trace_det run actual
    exact ⟨code, ret.trans en.returnedPC, sp, live, regs⟩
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
    have clauses := Quic.RangeInsert.frame (bytes s.mem) (address s) (countNat s) (indexNat s) (packetValue s) a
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
    change (if (countNat s ≤ 12 ∧ indexNat s ≤ countNat s) then (0 : UInt64) else 2).toBitVec = _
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

end Quic.RangeInsert.X86_64
