import Proofs.QuicCrxCompactARM64Validation
import Proofs.QuicCrxCompactARM64CompactPhase

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def returnPath (s : State) : ReturnPath :=
  if status (inputState s) = 2 then .malformed else
  if status (inputState s) = 1 then .shortage else .success

theorem validationStatus (s : State) :
    status (inputState s) = 0 ∨ status (inputState s) = 1 ∨ status (inputState s) = 2 := by
  unfold status
  split <;> (first | exact .inr (.inr rfl) | skip)
  split
  · exact .inr (.inl rfl)
  · exact .inl rfl

theorem returnPathStatus (s : State) :
    (returnPath s).status = BitVec.ofNat 64 (status (inputState s)) := by
  rcases validationStatus s with code | code | code <;>
    simp [returnPath, code, ReturnPath.status]

theorem noCopyPC (s : State) (skipped : validationPC s ≠ 33) :
    validationPC s = (returnPath s).index := by
  have empty (h : status (inputState s) = 0) : (inputState s).taken = 0 :=
    Classical.byContradiction fun nonempty => skipped (by simp [validationPC, h, nonempty])
  rcases validationStatus s with code | code | code
  · simp [validationPC, returnPath, code, empty code, ReturnPath.index]
  · simp [validationPC, returnPath, code, ReturnPath.index]
  · simp [validationPC, returnPath, code, ReturnPath.index]

theorem copyPC (s : State) (run : validationPC s = 33) :
    status (inputState s) = 0 ∧ 0 < (inputState s).taken := by
  rcases validationStatus s with h | h | h
  · exact ⟨h, Nat.pos_of_ne_zero fun z => by simp [validationPC, h, z] at run⟩
  · simp [validationPC, h] at run
  · simp [validationPC, h] at run

theorem nonzeroStateValid {s : Quic.Reference.CrxCompact.State}
    (success : status s = 0) (positive : 0 < s.taken) :
    ∃ first tail, s.ranges = first :: tail ∧ first.start = 0 ∧ s.taken ≤ first.stop ∧
      s.taken ≤ endOf s.ranges ∧ endOf s.ranges ≤ capacity ∧
      s.base + endOf s.ranges ≤ maxCryptoOffset := by
  have good : valid s = true ∧ endOf s.ranges ≤ capacity := by
    by_cases valid : valid s = true
    · refine ⟨valid, Nat.le_of_not_gt ?_⟩
      intro over
      simp [status, valid, over] at success
    · have bad := Bool.eq_false_iff.mpr valid
      simp [status, bad] at success
  have shape := good.1
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at shape
  generalize ranges : s.ranges = rs at *
  have minEnd (a : Range) (tail : List Range)
      (ordered : separated (a::tail) = true)
      (widths : tail.all (fun r => decide (r.start < r.stop)) = true) :
      a.stop ≤ endOf (a::tail) := by
    induction tail generalizing a with
    | nil => exact Nat.le_refl _
    | cons b tail ih =>
      simp only [separated, Bool.and_eq_true, decide_eq_true_eq, List.all_cons] at ordered widths
      have h := ih b ordered.2 widths.2
      change a.stop ≤ endOf (b :: tail)
      omega
  cases rs with
  | nil => simp [contiguousPrefix, ranges, Nat.ne_of_gt positive] at shape
  | cons first tail =>
    have firstFacts : first.start = 0 ∧ s.taken ≤ first.stop := by
      simpa [contiguousPrefix, ranges, Nat.ne_of_gt positive] using shape.1.2
    have widths := shape.1.1.1.2
    rw [List.all_cons, Bool.and_eq_true] at widths
    exact ⟨first, tail, rfl, firstFacts.1, firstFacts.2, Nat.le_trans firstFacts.2 (minEnd first tail shape.1.1.2 widths.2),
      good.2, shape.2⟩

def checkedTrace (k : Public) (s : State) : List Observation :=
  validationTrace k.entry s ++
    if validationPC s = 33 then
      let last := BitVec.ofNat 64 (endOf (inputState s).ranges)
      compactPhaseTrace k (inputTaken s) last ((inputRanges s) 0).2 (inputCount s-1)
    else returnTrace k.entry (returnPath s)

structure CheckedResult (os : OS) {l : Load os.profile} (s t : State) : Prop where
  complete : (machine os).complete l t
  abi : (machine os).abi l s t
  statusWord : reg t.cpu 0#5 = BitVec.ofNat 64 (status (inputState s))
  unchanged : validationPC s ≠ 33 → t.cpu.mem = s.cpu.mem
  compacted : validationPC s = 33 →
    let k := key l s
    let taken := inputTaken s
    let ranges := inputRanges s
    let n := inputCount s-1
    ∃ m : Memory, m.read8 = headerView (payloadView s.cpu.mem.read8 k.block taken.toNat
      (endOf (inputState s).ranges-taken.toNat)) k.space (inputBase s+taken) ∧
      t.cpu.mem = retiredRanges (shiftedRanges m k.space taken ranges n)
        k.space ((ranges 0).2-taken) (adjustedWords ranges taken) n

theorem checkedRun {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (count : inputCount s ≤ 4) :
    ∃ t, Chain ((machine os).step l) s (checkedTrace (key l s) s) t ∧
      CheckedResult os (l := l) s t := by
  let k := key l s
  have away : ∀ i : Fin words.length, site k.entry i.val ≠ k.resume := bodyAway entry
  obtain ⟨a, validateRun, validated⟩ := validationRun entry count
  have img : Image k.entry a.cpu.mem := by rw [validated.memory]; exact entry.1.image
  have link : reg a.cpu 30#5 = k.resume := (frameReg validated.frame 30#5 (by decide)).trans entry.1.link
  by_cases run : validationPC s = 33
  · rcases copyPC s run with ⟨succ, positive⟩
    obtain ⟨first, tail, ranges, _, _, takeEnd, room, _⟩ := nonzeroStateValid succ positive
    have view := decodedHeader s.cpu.mem k.space k.block count
    change (inputState s).base = (inputBase s).toNat ∧
      (inputState s).taken = (inputTaken s).toNat ∧
      (inputState s).ranges = rangeSeries (inputRanges s) 0 (inputCount s) at view
    have hasCount : 0 < inputCount s := by
      have count := congrArg List.length (ranges.symm.trans view.2.2)
      rw [rangeSeriesLength] at count
      simp at count
      omega
    have take := validated.takeReg
    have last := validated.lastReg run
    have lastWord : reg a.cpu 5#5 = BitVec.ofNat 64 (endOf (inputState s).ranges) := by
      rw [← last, BitVec.ofNat_toNat]
      rfl
    have previousCount : (reg a.cpu 2#5).toNat = (inputCount s-1)+1 := by
      rw [validated.countReg]
      omega
    have geometry : Geometry os.profile (linkedImage os.profile) k := entry.2.1
    obtain ⟨m, t, active, done, live, result, frame, bytes, mem⟩ :=
      compactPhase geometry (by rw [validated.pc, run]; rfl) validated.live img away
        validated.spaceReg validated.blockReg link
        (by rw [validated.memory]; exact entry.1.spaceRead)
        (by rw [validated.memory]; exact entry.1.spaceWrite)
        (by rw [validated.memory]; exact entry.1.blockRead)
        (by rw [validated.memory]; exact entry.1.blockWrite)
        (by rw [take, ← view.2.1]; exact positive)
        (by rw [take, ← view.2.1, last]; exact takeEnd)
        (by rw [last]; exact room) previousCount (by omega)
    change Chain (step k.entry k.resume) a _ t at active
    rw [take, lastWord, validated.memory] at active
    refine ⟨t, ?_, done, ⟨done, live, frameTrans validated.frame frame⟩, ?_,
      fun h => False.elim (h run), ?_⟩
    · simp only [checkedTrace, if_pos run]
      exact chainAppend validateRun active
    · simpa only [succ] using result
    · intro _
      rw [take, last, validated.baseReg, validated.memory] at bytes
      rw [take, validated.memory] at mem
      exact ⟨m, bytes, mem⟩
  · obtain ⟨ret, done, live, result, mem, frame⟩ := returnStep (returnPath s)
      ((validated.pc).trans (congrArg (site k.entry) (noCopyPC s run))) validated.live img away link
    refine ⟨returned k.resume (returnPath s) a, ?_, done, ⟨done, live, frameTrans validated.frame frame⟩,
      result.trans (returnPathStatus s), fun _ => mem.trans validated.memory,
      fun h => False.elim (run h)⟩
    simp only [checkedTrace, if_neg run]
    exact chainAppend validateRun ret

end Quic.CrxCompact.ARM64
