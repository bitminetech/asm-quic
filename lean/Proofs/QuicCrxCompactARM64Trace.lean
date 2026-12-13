import Proofs.QuicCrxCompactARM64Output

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load Event Access)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def Supported (os : OS) (m : Bytes) (k : Public) (t : List Observation) : Prop :=
  ∀ o ∈ t, Safe os.profile (linkedImage os.profile) m k o ∧ o.effects = []

theorem supportedAppend {os m k a b} :
    Supported os m k (a ++ b) ↔ Supported os m k a ∧ Supported os m k b := by
  simp only [Supported, List.mem_append]
  constructor
  · exact fun h => ⟨fun o mem => h o (.inl mem), fun o mem => h o (.inr mem)⟩
  · rintro ⟨a,b⟩ o (e | e)
    · exact a o e
    · exact b o e

theorem fetchedFit {os : OS} {k : Public} (geom : Geometry os.profile (linkedImage os.profile) k)
    (j : Nat) (hi : j < 72) :
    FitsLive (codeLoan (linkedImage os.profile) k) ⟨.fetch, site k.entry j, 4⟩ := by
  let code := codeLoan (linkedImage os.profile) k
  have h := geom.readValid code (by simp [code, reads])
  have size : code.size = 288 := by cases os <;> rfl
  exact offsetFits code h (4*j) 4 (by omega) (by decide) .fetch

theorem tracePlain {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) (j : Nat) (hi : j < 72) :
    Safe os.profile (linkedImage os.profile) m k (plain k.entry j) ∧ (plain k.entry j).effects = [] :=
  ⟨⟨rfl, fetchedFit geom j hi, by simp [plain]⟩, rfl⟩

def AccessSafe (os : OS) (m : Bytes) (k : Public) (e : Event) : Prop :=
  match e.kind with
    | .fetch => False
    | .read => FitsLive (header k) e ∨ FitsLive (active m k) e ∨
        FitsLive (source m k) e ∨ FitsLive (stackLoan os.profile k) e
    | .write => status (decode m k.space k.block) = 0 ∧
        (decode m k.space k.block).taken ≠ 0 ∧
        (FitsLive (header k) e ∨ FitsLive (active m k) e ∨ FitsLive (destination m k) e)

theorem traceData {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) (j : Nat) (hi : j < 72)
    (e : Event) (permitted : AccessSafe os m k e) :
    let o : Observation := ⟨⟨.fetch, site k.entry j, 4⟩, [e], []⟩
    Safe os.profile (linkedImage os.profile) m k o ∧ o.effects = [] := by
  refine ⟨⟨rfl, fetchedFit geom j hi, ?_⟩, rfl⟩
  intro f h
  have eq : f = e := List.mem_singleton.mp h
  subst f
  exact permitted

theorem tracePlainMap {os : OS} {m : Bytes} {k : Public} (geom : Geometry os.profile (linkedImage os.profile) k)
    (q : List Nat) (bound : ∀ j ∈ q, j < 72) : Supported os m k (q.map (plain k.entry)) := by
  intro o h
  obtain ⟨j, mem, rfl⟩ := List.mem_map.mp h
  exact tracePlain geom j (bound j mem)

theorem activeFit {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k)
    (j off wid : Nat) (hj : j < activeCount m k) (hf : off+wid ≤ 16) (hw : 0 < wid) (act : Access) :
    FitsLive (active m k) ⟨act, offset (slotAt k.space j) off, wid⟩ := by
  have max : activeCount m k ≤ 4 := by unfold activeCount; dsimp only; split <;> omega
  have v : (active m k).Valid := by
    have big : k.space.toNat + spaceSize ≤ 2^64 := geom.spaceValid
    change (offset k.space rangesOffset).toNat + 16 * activeCount m k ≤ 2^64
    rw [offsetNat _ _ (by unfold rangesOffset spaceSize at *; omega)]
    unfold rangesOffset spaceSize at *
    omega
  have h := offsetFits (active m k) v (16*j+off) wid (by change _ ≤ 16 * activeCount m k; omega) hw act
  change FitsLive (active m k) ⟨act, offset (offset k.space rangesOffset) (16*j+off), wid⟩ at h
  simpa only [slotAt, offsetAdd, Nat.add_assoc] using h

theorem activeCountInput {os : OS} {l : Load os.profile} {s : State} (count : inputCount s ≤ 4) :
    activeCount s.cpu.mem.read8 (key l s) = inputCount s := by
  unfold activeCount
  simp only [read64Layout]
  exact if_pos count

theorem sourceValid {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k)
    (room : endOf (decode m k.space k.block).ranges ≤ capacity)
    (positive : 0 < (decode m k.space k.block).taken)
    (takeEnd : (decode m k.space k.block).taken ≤ endOf (decode m k.space k.block).ranges)
    (movedExact : moved m k = endOf (decode m k.space k.block).ranges - (decode m k.space k.block).taken) :
    (source m k).Valid ∧ (destination m k).Valid := by
  have large : k.block.toNat + capacity ≤ 2^64 := geom.blockValid
  change (offset k.block (decode m k.space k.block).taken).toNat + moved m k ≤ 2^64 ∧
    k.block.toNat + moved m k ≤ 2^64
  rw [movedExact]
  constructor
  · by_cases le : k.block.toNat + (decode m k.space k.block).taken < 2^64
    · rw [offsetNat _ _ le]
      omega
    · have empty : endOf (decode m k.space k.block).ranges - (decode m k.space k.block).taken = 0 := by omega
      rw [empty]
      have hi := (offset k.block (decode m k.space k.block).taken).isLt
      omega
  · omega

theorem traceHeader {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) : Supported os m k (headerTrace k.entry k.space) := by
  intro o ho
  simp only [headerTrace, List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
  · exact traceData geom 0 (by decide) _ (.inl (headerCountFits geom))
  · exact tracePlain geom _ (by decide)
  · exact tracePlain geom _ (by decide)
  · exact traceData geom 3 (by decide) _ (.inl (by
      simpa [header] using offsetFits (header k) (headerValid geom) 0 16 (by change 16 ≤ 24; decide) (by decide) .read))
  · exact tracePlain geom _ (by decide)
  · exact tracePlain geom _ (by decide)

theorem traceScanLoop {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k)
    (ranges : Nat → Word × Word) (i : Nat) (cur : Word) (n : Nat) (hi : i+n < activeCount m k) :
    Supported os m k (scanLoopTrace k.entry (slotAt k.space) ranges i cur n) := by
  induction n generalizing i cur with
  | zero =>
    intro o ho
    simp only [scanLoopTrace, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl <;> exact tracePlain geom _ (by decide)
  | succ n ih =>
    rw [scanLoopTrace, supportedAppend]
    constructor
    · intro o ho
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl
      · exact tracePlain geom _ (by decide)
      · exact tracePlain geom _ (by decide)
      · apply traceData geom 17 (by decide)
        exact .inr (.inl (by simpa only [offsetZero] using activeFit geom (i+1) 0 16 (by omega) (by decide) (by decide) .read))
      · exact tracePlain geom _ (by decide)
      · exact tracePlain geom _ (by decide)
    · split
      · simp [Supported]
      · rw [supportedAppend]
        constructor
        · intro o ho
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
          rcases ho with rfl | rfl <;> exact tracePlain geom _ (by decide)
        · split
          · simp [Supported]
          · rw [supportedAppend]
            constructor
            · intro o ho
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
              rcases ho with rfl | rfl <;> exact tracePlain geom _ (by decide)
            · exact ih (i+1) (ranges (i+1)).2 (by omega)

theorem traceGuard {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k)
    (taken : Word) (ranges : Nat → Word × Word) (n : Nat) (hi : n ≤ activeCount m k) :
    Supported os m k (rangesGuardTrace k.entry k.space taken ranges n) := by
  cases n with
  | zero => simp [Supported, rangesGuardTrace]
  | succ n =>
    rw [rangesGuardTrace, supportedAppend, supportedAppend]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro o ho
      simp only [firstScanTrace, List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl
      · exact tracePlain geom _ (by decide)
      · apply traceData geom 7 (by decide)
        exact .inr (.inl (by simpa only [offsetZero] using activeFit geom 0 0 16 (by omega) (by decide) (by decide) .read))
    · intro o ho
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
      have h := List.mem_range.mp hj
      have small : (firstVerdict (ranges 0).1 (ranges 0).2 taken).1 ≤ 14 := by
        unfold firstVerdict
        split <;> (try decide)
        split <;> (try decide)
        split <;> (try decide)
        split <;> decide
      exact tracePlain geom _ (by omega)
    · split
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | h
        · exact tracePlain geom _ (by decide)
        · exact traceScanLoop geom ranges 0 (ranges 0).2 n (by omega) o h
      · simp [Supported]

theorem traceTail {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) (base taken last : Word) :
    Supported os m k (tailTraceFor k.entry base taken last) := by
  intro o ho
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
  have h := List.mem_range.mp hj
  have small : (tailPlan base taken last).1 ≤ 33 := by
    unfold tailPlan
    split <;> (try decide)
    split <;> (try decide)
    split <;> (try decide)
    split <;> (try decide)
    split <;> decide
  exact tracePlain geom _ (by omega)

theorem traceValidation {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (count : inputCount s ≤ 4) :
    Supported os s.cpu.mem.read8 (key l s) (validationTrace l.actualEntry s) := by
  let k := key l s
  have geom : Geometry os.profile (linkedImage os.profile) k := entry.2.1
  unfold validationTrace
  dsimp only
  rw [supportedAppend, supportedAppend]
  refine ⟨⟨traceHeader geom, traceGuard geom _ _ _ (by rw [activeCountInput count]; exact Nat.le_refl _)⟩, ?_⟩
  split
  · simp [Supported]
  · exact traceTail geom _ _ _

structure CanCommit (m : Bytes) (k : Public) : Prop where
  code : status (decode m k.space k.block) = 0
  taken : (decode m k.space k.block).taken ≠ 0

theorem traceCopy {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) (good : CanCommit m k)
    (sourceLive : (source m k).Valid) (targetLive : (destination m k).Valid)
    (i n : Nat) (hi : i+n ≤ moved m k) :
    Supported os m k (copyTrace k.entry (source m k).base k.block i n) := by
  induction n generalizing i with
  | zero =>
    intro o h
    simp only [copyTrace, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl <;> exact tracePlain geom _ (by decide)
  | succ n ih =>
    rw [copyTrace, supportedAppend]
    refine ⟨?_, ih (i+1) (by omega)⟩
    intro o h
    simp only [copyIteration, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tracePlain geom _ (by decide)
    · exact tracePlain geom _ (by decide)
    · exact traceData geom 40 (by decide) _ (.inr (.inr (.inl
        (offsetFits (source m k) sourceLive i 1 (by change _ ≤ moved m k; omega) (by decide) .read))))
    · exact traceData geom 41 (by decide) _ ⟨good.code, good.taken, .inr (.inr
        (offsetFits (destination m k) targetLive i 1 (by change _ ≤ moved m k; omega) (by decide) .write))⟩
    · exact tracePlain geom _ (by decide)
    · exact tracePlain geom _ (by decide)

theorem readSlot {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) (j : Nat) (hj : j < activeCount m k) :
    AccessSafe os m k ⟨.read, slotAt k.space j, 16⟩ :=
  .inr (.inl (by simpa only [offsetZero] using activeFit geom j 0 16 hj (by decide) (by decide) .read))

theorem writeSlot {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) (good : CanCommit m k)
    (j : Nat) (hj : j < activeCount m k) :
    AccessSafe os m k ⟨.write, slotAt k.space j, 16⟩ :=
  ⟨good.code, good.taken, .inr (.inl (by
    simpa only [offsetZero] using activeFit geom j 0 16 hj (by decide) (by decide) .write))⟩

theorem traceShiftTail {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) (good : CanCommit m k)
    (i n : Nat) (hi : i+n < activeCount m k) :
    Supported os m k (shiftTailTrace k.entry (slotAt k.space) i n) := by
  induction n generalizing i with
  | zero =>
    intro o h
    simp only [shiftTailTrace, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl <;> exact tracePlain geom _ (by decide)
  | succ n ih =>
    rw [shiftTailTrace, supportedAppend, supportedAppend]
    refine ⟨⟨?_, ?_⟩, ih (i+1) (by omega)⟩
    · intro o h
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact tracePlain geom _ (by decide)
      · exact tracePlain geom _ (by decide)
      · exact traceData geom 51 (by decide) _ (readSlot geom (i+1) (by omega))
    · intro o h
      simp only [shiftIteration, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact tracePlain geom _ (by decide)
      · exact tracePlain geom _ (by decide)
      · exact traceData geom 54 (by decide) _ (writeSlot geom good (i+1) (by omega))
      · exact tracePlain geom _ (by decide)

theorem traceSlideTail {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) (good : CanCommit m k)
    (i n : Nat) (hi : i+n < activeCount m k) :
    Supported os m k (slideTailTrace k.entry (slotAt k.space) i n) := by
  induction n generalizing i with
  | zero =>
    intro o h
    have eq := List.mem_singleton.mp h
    subst o
    exact tracePlain geom _ (by decide)
  | succ n ih =>
    rw [slideTailTrace, supportedAppend]
    refine ⟨?_, ih (i+1) (by omega)⟩
    intro o h
    simp only [slideTrace, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact tracePlain geom _ (by decide)
    · rw [← slotSucc]
      exact traceData geom 62 (by decide) _ (readSlot geom (i+1) (by omega))
    · exact traceData geom 63 (by decide) _ (writeSlot geom good i (by omega))
    · exact tracePlain geom _ (by decide)
    · exact tracePlain geom _ (by decide)

theorem traceRetire {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) (good : CanCommit m k)
    (firstEnd : Word) (n : Nat) (hi : n < activeCount m k) :
    Supported os m k (retireRangesTrace k.entry k.space firstEnd n) := by
  have readFirst : AccessSafe os m k ⟨.read, offset k.space 432, 8⟩ :=
    .inr (.inl (by
      have fit := activeFit (m := m) geom 0 8 8 (by omega) (by decide) (by decide) .read
      rw [slotAt, offsetAdd] at fit
      exact fit))
  have writeCount : AccessSafe os m k ⟨.write, offset k.space countOffset, 8⟩ :=
    ⟨good.code, good.taken, .inl (headerCountFits geom)⟩
  unfold retireRangesTrace
  rw [supportedAppend]
  constructor
  · unfold retireTrace
    rw [supportedAppend]
    constructor
    · intro o h
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact traceData geom 56 (by decide) _ readFirst
      · exact tracePlain geom _ (by decide)
    · split
      · intro o h
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact tracePlain geom _ (by decide)
        · exact traceData geom 59 (by decide) _ writeCount
        · exact tracePlain geom _ (by decide)
      · simp [Supported]
  · split
    · exact traceSlideTail geom good 0 n (by omega)
    · simp [Supported]

theorem traceShift {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) (good : CanCommit m k)
    (n : Nat) (hi : n < activeCount m k) :
    Supported os m k (shiftRangesTrace k.entry k.space n) := by
  rw [shiftRangesTrace, supportedAppend]
  refine ⟨?_, traceShiftTail geom good 0 n (by omega)⟩
  intro o h
  simp only [shiftFirstTrace, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact tracePlain geom _ (by decide)
  · exact tracePlain geom _ (by decide)
  · exact traceData geom 46 (by decide) _ (.inr (.inl
      (activeFit geom 0 8 8 (by omega) (by decide) (by decide) .read)))
  · exact tracePlain geom _ (by decide)
  · exact traceData geom 48 (by decide) _ (writeSlot geom good 0 (by omega))

theorem traceReturn {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) (path : ReturnPath) :
    Supported os m k (returnTrace k.entry path) := by
  intro o h
  simp only [returnTrace, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl <;> exact tracePlain geom _ (by cases path <;> decide)

theorem tracePublish {os : OS} {m : Bytes} {k : Public}
    (geom : Geometry os.profile (linkedImage os.profile) k) (good : CanCommit m k) :
    Supported os m k (publishTrace k.entry k.space) := by
  intro o h
  simp only [publishTrace, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact tracePlain geom _ (by decide)
  · exact traceData geom 34 (by decide) _ ⟨good.code, good.taken, .inl (by
      simpa [header] using offsetFits (header k) (headerValid geom) 0 16
        (by change 16 ≤ 24; decide) (by decide) .write)⟩
  · exact tracePlain geom _ (by decide)
  · exact tracePlain geom _ (by decide)
  · exact tracePlain geom _ (by decide)

theorem traceChecked {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (count : inputCount s ≤ 4) :
    Supported os s.cpu.mem.read8 (key l s) (checkedTrace (key l s) s) := by
  let k := key l s
  have geom : Geometry os.profile (linkedImage os.profile) k := entry.2.1
  unfold checkedTrace
  rw [supportedAppend]
  refine ⟨traceValidation entry count, ?_⟩
  split
  · rename_i run
    obtain ⟨code, positive⟩ := copyPC s run
    obtain ⟨a, tail, shape, _, _, takeEnd, room, _⟩ := nonzeroStateValid code positive
    have nPos : 0 < inputCount s := by
      have view := decodedHeader s.cpu.mem k.space k.block count
      have eq : (inputState s).ranges = rangeSeries (inputRanges s) 0 (inputCount s) := view.2.2
      have same := congrArg List.length (shape.symm.trans eq)
      rw [rangeSeriesLength] at same
      simp at same
      omega
    have good : CanCommit s.cpu.mem.read8 k := ⟨code, Nat.ne_of_gt positive⟩
    have view := decodedHeader s.cpu.mem k.space k.block count
    have take : (inputState s).taken = (inputTaken s).toNat := view.2.1
    have movedExact : moved s.cpu.mem.read8 k =
        endOf (inputState s).ranges - (inputState s).taken := by
      unfold moved
      change (if status (inputState s) = 0 ∧ (inputState s).taken ≠ 0 then _ else _) = _
      rw [if_pos ⟨code, Nat.ne_of_gt positive⟩]
      rfl
    have live := sourceValid geom room positive takeEnd movedExact
    have active : inputCount s-1 < activeCount s.cpu.mem.read8 k := by
      rw [activeCountInput count]
      omega
    have sourceBase : (source s.cpu.mem.read8 k).base = offset k.block (inputTaken s).toNat :=
      congrArg (offset k.block) take
    have length : (BitVec.ofNat 64 (endOf (inputState s).ranges)).toNat - (inputTaken s).toNat =
        moved s.cpu.mem.read8 k := by
      rw [movedExact, take, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      unfold capacity at room
      omega
    have copied := traceCopy geom good live.1 live.2 0 (moved s.cpu.mem.read8 k)
      (by rw [Nat.zero_add]; exact Nat.le_refl _)
    rw [sourceBase] at copied
    simp only [compactPhaseTrace, publishCopyTrace, supportedAppend, length]
    exact ⟨⟨⟨⟨tracePublish geom good, copied⟩,
      traceShift geom good _ active⟩, traceRetire geom good _ _ active⟩, traceReturn geom .success⟩
  · exact traceReturn geom _

end Quic.CrxCompact.ARM64
