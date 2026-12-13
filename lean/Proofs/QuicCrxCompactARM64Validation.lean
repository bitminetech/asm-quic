import Proofs.QuicCrxCompactARM64Guard
import Proofs.QuicCrxCompactARM64Frame

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def inputCount (s : State) : Nat :=
  (s.cpu.mem.read64 (offset (reg s.cpu 0#5) countOffset)).toNat

def inputBase (s : State) : Word :=
  s.cpu.mem.read64 (offset (reg s.cpu 0#5) baseOffset)

def inputTaken (s : State) : Word :=
  s.cpu.mem.read64 (offset (reg s.cpu 0#5) takenOffset)

def inputRanges (s : State) : Nat → Word × Word := rangeWords s.cpu.mem (reg s.cpu 0#5)

def inputState (s : State) : Quic.Reference.CrxCompact.State :=
  decode s.cpu.mem.read8 (reg s.cpu 0#5) (reg s.cpu 1#5)

def tailTraceFor (base origin taken last : Word) : List Observation :=
  (List.range ((tailPlan origin taken last).1 - 24)).map (fun i => plain base (24+i))

def validationTrace (base : Word) (s : State) : List Observation :=
  let space := reg s.cpu 0#5
  let taken := inputTaken s
  let ranges := inputRanges s
  let count := inputCount s
  headerTrace base space ++ rangesGuardTrace base space taken ranges count ++
    match rangesGuardEnd taken ranges count with
    | none => []
    | some last => tailTraceFor base (inputBase s) taken last

def validationPC (s : State) : Nat :=
  let code := status (inputState s)
  if code = 2 then 68 else if code = 1 then 66
  else if (inputState s).taken = 0 then 70 else 33

private theorem takenNatZero (v : Word) : v.toNat = 0 ↔ v = 0#64 :=
  ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩

private theorem acceptedTakenBound (taken : Word) (ranges : Nat → Word × Word) (n : Nat) (last : Word)
    (accepted : rangesGuardEnd taken ranges (n+1) = some last) :
    taken.toNat ≤ last.toNat := by
  simp only [rangesGuardEnd] at accepted
  split at accepted
  · rename_i good
    have first := ((firstVerdictOk _ _ _).mp good).2
    have ordered := scanEndMonotone ranges 0 n (ranges 0).2 last accepted
    rcases first with z | bounds
    · simp [z]
    · omega
  · contradiction

private theorem rejectedMalformed (s : State) (count : inputCount s ≤ 4)
    (rejected : rangesGuardEnd (inputTaken s) (inputRanges s) (inputCount s) = none) :
    validationPC s = 68 := by
  have view := decodedHeader s.cpu.mem (reg s.cpu 0#5) (reg s.cpu 1#5) count
  change (inputState s).base = (inputBase s).toNat ∧
    (inputState s).taken = (inputTaken s).toNat ∧
    (inputState s).ranges = rangeSeries (inputRanges s) 0 (inputCount s) at view
  have shape := (rangesGuardReference (inputTaken s) (inputRanges s) (inputCount s)).1
  rw [rejected] at shape
  have malformed : valid (inputState s) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    unfold valid at h
    simp only [view.2.2, view.2.1, contiguousPrefix, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, takenNatZero] at h
    have facts := h.1
    have impossible := shape.mpr (Or.inl ⟨facts.1.1.2, facts.1.2, facts.2⟩)
    contradiction
  simp [validationPC, status, malformed]

private theorem acceptedPC (s : State) (count : inputCount s ≤ 4) (last : Word)
    (accepted : rangesGuardEnd (inputTaken s) (inputRanges s) (inputCount s) = some last)
    (b : CPU) (baseReg : reg b 3#5 = inputBase s) (takeReg : reg b 4#5 = inputTaken s)
    (endReg : reg b 5#5 = last) : (checkedTail b).2 = validationPC s := by
  have view := decodedHeader s.cpu.mem (reg s.cpu 0#5) (reg s.cpu 1#5) count
  change (inputState s).base = (inputBase s).toNat ∧
    (inputState s).taken = (inputTaken s).toNat ∧
    (inputState s).ranges = rangeSeries (inputRanges s) 0 (inputCount s) at view
  have guard := rangesGuardReference (inputTaken s) (inputRanges s) (inputCount s)
  have endNat : last.toNat = endOf (inputState s).ranges := (guard.2 last accepted).trans
    (congrArg endOf view.2.2).symm
  have ok := guard.1.mp (by simp [accepted])
  have width : (inputState s).ranges.length ≤ 4 := by
    rw [view.2.2, rangeSeriesLength]
    exact count
  rw [checkTailReference, baseReg, takeReg, endReg, endNat, ← view.1, ← view.2.1]
  simp only [← takenNatZero, ← view.2.1]
  rcases ok with shape | empty
  · have prefixValid : contiguousPrefix (inputState s) = true := by
      simpa [contiguousPrefix, view.2.1, view.2.2, takenNatZero] using shape.2.2
    have takeBound : (inputState s).taken ≤ endOf (inputState s).ranges := by
      rw [view.2.1, ← endNat]
      cases num : inputCount s with
      | zero =>
        have z : inputTaken s = 0#64 := by
          simpa [num, rangeSeries] using shape.2.2
        simp [z]
      | succ n => exact acceptedTakenBound _ _ n last (by simpa [num] using accepted)
    have validExactly : valid (inputState s) =
        decide ((inputState s).base + endOf (inputState s).ranges ≤ maxCryptoOffset) := by
      unfold valid
      have nonempty : ((inputState s).ranges.all fun r => decide (r.start < r.stop)) = true := by
        rw [view.2.2]
        exact shape.1
      have ordered : separated (inputState s).ranges = true := by
        rw [view.2.2]
        exact shape.2.1
      simp only [width, decide_true, Bool.true_and, nonempty, ordered, prefixValid, Bool.and_true]
    simp only [validationPC, status, validExactly, Nat.not_lt.mpr takeBound, false_or]
    by_cases route : (inputState s).base + endOf (inputState s).ranges ≤ maxCryptoOffset <;>
      by_cases cap : capacity < endOf (inputState s).ranges <;>
      simp [route, cap, Nat.not_lt.mpr, Nat.lt_of_not_ge]
  · have noRanges : (inputState s).ranges = [] := by simp [view.2.2, empty, rangeSeries]
    by_cases noneTaken : (inputState s).taken = 0 <;>
      by_cases route : (inputState s).base ≤ maxCryptoOffset <;>
      simp [validationPC, status, valid, contiguousPrefix, noRanges, noneTaken, route,
        capacity, endOf, separated, Nat.not_lt.mpr, Nat.lt_of_not_ge ]

structure Prepared (base : Word) (s t : State) : Prop where
  pc : t.cpu.pc = site base (validationPC s)
  live : t.cpu.status = .Running
  frame : frame s t
  memory : t.cpu.mem = s.cpu.mem
  spaceReg : reg t.cpu 0#5 = reg s.cpu 0#5
  blockReg : reg t.cpu 1#5 = reg s.cpu 1#5
  countReg : (reg t.cpu 2#5).toNat = inputCount s
  baseReg : reg t.cpu 3#5 = inputBase s
  takeReg : reg t.cpu 4#5 = inputTaken s
  lastReg : validationPC s = 33 → (reg t.cpu 5#5).toNat = endOf (inputState s).ranges

theorem validationRun {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (count : inputCount s ≤ 4) :
    ∃ t, Chain ((machine os).step l) s (validationTrace l.actualEntry s) t ∧
      Prepared l.actualEntry s t := by
  let base := l.actualEntry
  let initial := loadedHeader base s
  have away := bodyAway entry
  have start : s.cpu.pc = site base 0 := by simpa [site, base] using entry.1.pc
  have head := readHeader start entry.1.live entry.1.image away entry.1.spaceRead count
  have low0 : reg initial.cpu 0#5 = reg s.cpu 0#5 := by
    simp [initial, loadedHeader, State.setPC, State.setPState, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  have low1 : reg initial.cpu 1#5 = reg s.cpu 1#5 := by
    simp [initial, loadedHeader, State.setPC, State.setPState, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  have low2 : (reg initial.cpu 2#5).toNat = inputCount s := by
    simp [initial, loadedHeader, inputCount, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write]
  have low3 : reg initial.cpu 3#5 = inputBase s := by
    simp [initial, loadedHeader, inputBase, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write]
  have low4 : reg initial.cpu 4#5 = inputTaken s := by
    simp [initial, loadedHeader, inputTaken, State.setPC, State.setPState, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write]
  have low5 : reg initial.cpu 5#5 = 0#64 := by
    simp [initial, loadedHeader, State.setPC, State.setPState, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write]
  have pos : initial.cpu.pc = site base (if inputCount s = 0 then 24 else 6) := by
    simp [initial, loadedHeader, inputCount, State.setPC, takenNatZero]
  have headerFrame : frame s initial := by
    refine ⟨?_, ?_, rfl, rfl⟩
    · intro r saved
      have n2 : r ≠ 2#5 := by rintro rfl; contradiction
      have n3 : r ≠ 3#5 := by rintro rfl; contradiction
      have n4 : r ≠ 4#5 := by rintro rfl; contradiction
      have n5 : r ≠ 5#5 := by rintro rfl; contradiction
      simp [initial, loadedHeader, State.setPC, State.setPState, State.writeReg64,
        RegFile.read, RegFile.write, n2, n3, n4, n5]
    · cases s
      rfl
  have grants (j : Nat) (h : j < inputCount s) :
      initial.cpu.mem.canRead (slotAt (reg s.cpu 0#5) j) 8 = true ∧
      initial.cpu.mem.canRead (offset (slotAt (reg s.cpu 0#5) j) 8) 8 = true := by
    change s.cpu.mem.canRead _ 8 = true ∧ s.cpu.mem.canRead _ 8 = true
    rw [slotAt, offsetAdd]
    constructor
    · exact readSubset _ _ _ _ _ (by unfold rangesOffset spaceSize; omega) entry.1.spaceRead
    · exact readSubset _ _ _ _ _ (by unfold rangesOffset spaceSize; omega) entry.1.spaceRead
  obtain ⟨b, scan, result⟩ := guardedRanges pos entry.1.live entry.1.image away low0 low4 low2 low5 grants
  have mem : b.cpu.mem = s.cpu.mem := by
    have eq := congrArg Arm64.State.mem result.state
    exact eq
  have live : b.cpu.status = .Running := by
    have eq := congrArg Arm64.State.status result.state
    exact eq.trans entry.1.live
  have image : Image base b.cpu.mem := by rw [mem]; exact entry.1.image
  have frameB : frame s b := frameTrans headerFrame
    ⟨fun r h => result.preserved r (.inr h),
       congrArg (fun cpu : CPU => {cpu with mem := initial.cpu.mem}) result.state,
       congrArg Memory.perm mem, result.outside⟩
  have b0 : reg b.cpu 0#5 = reg s.cpu 0#5 := (result.preserved 0#5 (by decide)).trans low0
  have b1 : reg b.cpu 1#5 = reg s.cpu 1#5 := (result.preserved 1#5 (by decide)).trans low1
  have b2 : (reg b.cpu 2#5).toNat = inputCount s := by simpa only [State.readReg64] using
    (congrArg BitVec.toNat (result.preserved 2#5 (by decide))).trans low2
  have b3 : reg b.cpu 3#5 = inputBase s := (result.preserved 3#5 (by decide)).trans low3
  have b4 : reg b.cpu 4#5 = inputTaken s := (result.preserved 4#5 (by decide)).trans low4
  have fixed : rangeWords initial.cpu.mem (reg s.cpu 0#5) = inputRanges s := rfl
  rw [fixed] at result scan
  cases observed : rangesGuardEnd (inputTaken s) (inputRanges s) (inputCount s) with
  | none =>
    have no := rejectedMalformed s count observed
    have pcB : b.cpu.pc = site base 68 := by simpa [observed] using result.pc
    refine ⟨b, ?_, ?_⟩
    · simpa [validationTrace, observed] using chainAppend head scan
    · exact ⟨pcB.trans (congrArg (site base) no.symm), live, frameB, mem, b0, b1, b2, b3, b4,
        fun h => by rw [no] at h; contradiction⟩
  | some last =>
    have pcB : b.cpu.pc = site base 24 := by simpa [observed] using result.pc
    have value := result.lastReg last observed
    obtain ⟨t, tail, done, memTail, liveTail, outsideTail, shellTail, regsTail⟩ :=
      validateTail pcB live image away
    have pcT := done.trans (congrArg (site base) (acceptedPC s count last observed b.cpu b3 b4 value))
    have frameT : frame s t := frameTrans frameB
      ⟨fun r h => regsTail r (by intro eq; subst r; contradiction),
        congrArg (fun cpu : CPU => {cpu with mem := b.cpu.mem}) shellTail,
        congrArg Memory.perm memTail, outsideTail⟩
    refine ⟨t, ?_, pcT, liveTail.trans live, frameT, memTail.trans mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [validationTrace, observed, tailTrace, checkedTail, b3, b4, value,
        List.append_assoc] using chainAppend head (chainAppend scan tail)
    · exact (regsTail 0#5 (by decide)).trans b0
    · exact (regsTail 1#5 (by decide)).trans b1
    · simpa only [State.readReg64] using (congrArg BitVec.toNat (regsTail 2#5 (by decide))).trans b2
    · exact (regsTail 3#5 (by decide)).trans b3
    · exact (regsTail 4#5 (by decide)).trans b4
    · intro _
      have lastNat : last.toNat = endOf (rangeSeries (inputRanges s) 0 (inputCount s)) :=
        (rangesGuardReference (inputTaken s) (inputRanges s) (inputCount s)).2 last observed
      have v := decodedHeader s.cpu.mem (reg s.cpu 0#5) (reg s.cpu 1#5) count
      have same : reg t.cpu 5#5 = last := (regsTail 5#5 (by decide)).trans value
      rw [same, lastNat]
      exact (congrArg endOf v.2.2).symm

end Quic.CrxCompact.ARM64
