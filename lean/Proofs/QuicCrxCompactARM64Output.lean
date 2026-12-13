import Proofs.QuicCrxCompactARM64Metadata

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem rangeOutputSlots {s : Quic.Reference.CrxCompact.State}
    (ranges : Nat → Word × Word) (n : Nat) (hn : n < 4)
    (view : s.ranges = rangeSeries ranges 0 (n+1))
    (success : status s = 0) (positive : 0 < s.taken) :
    let output := (compact s).2.ranges
    let retire := decide (s.taken = (ranges 0).2.toNat)
    let rows := fun j => shifted s.taken (toRange (ranges j))
    output.length = (if retire then n else n+1) ∧
      output ++ (if output.length < s.ranges.length
        then [(s.ranges.getLast?.map (shifted s.taken)).getD ⟨0,0⟩] else []) =
      finalSlots rows n retire := by
  dsimp only
  have view' : s.ranges = toRange (ranges 0) :: rangeSeries ranges 1 n := view
  rw [compactRanges view' success (Nat.ne_of_gt positive), view', rangeSeriesStartsOne]
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  by_cases gone : s.taken = (ranges 0).2.toNat <;>
    rcases choices with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [toRange, gone, finalSlots, List.range_succ_eq_map]

theorem unchangedCountWord {os : OS} {k : Public} (geom : Geometry os.profile (linkedImage os.profile) k)
    (m : Bytes) (taken length : Nat) (room : length ≤ capacity) (base : Word) :
    word (headerView (payloadView m k.block taken length) k.space base) (offset k.space countOffset) =
      word m (offset k.space countOffset) := by
  have same (i : Nat) (hi : i < 8) :
      headerView (payloadView m k.block taken length) k.space base (offset (offset k.space countOffset) i) =
        m (offset (offset k.space countOffset) i) := by
    unfold headerView
    rw [encodeWordUnchanged, encodeWordUnchanged]
    · exact payloadSpaceOutside geom _ _ _ room
        (by rw [offsetAdd]; exact spaceContainsOffset geom.spaceValid (by unfold countOffset spaceSize; omega))
    · intro j hj
      rw [offsetAdd, offsetAdd]
      apply splitSpaceOffsets geom.spaceValid <;> simp only [countOffset, baseOffset, spaceSize] <;> omega
    · intro j hj
      rw [offsetAdd, offsetAdd]
      apply splitSpaceOffsets geom.spaceValid <;> simp only [countOffset, takenOffset, spaceSize] <;> omega
  unfold word
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, same 0 (by decide), same 1 (by decide), same 2 (by decide),
    same 3 (by decide), same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]

theorem checkedResultExpected {os : OS} {l : Load os.profile} {s t : State}
    (entry : Entered (machine os) l s) (count : inputCount s ≤ 4)
    (result : CheckedResult os (l := l) s t) :
    (reg t.cpu 0#5, t.cpu.mem.read8) = expected s.cpu.mem.read8 (key l s).space (key l s).block := by
  let k := key l s
  change (reg t.cpu 0#5, t.cpu.mem.read8) = expected s.cpu.mem.read8 k.space k.block
  have input : decode s.cpu.mem.read8 k.space k.block = inputState s := rfl
  have view := decodedHeader s.cpu.mem k.space k.block count
  change (inputState s).base = (inputBase s).toNat ∧ (inputState s).taken = (inputTaken s).toNat ∧
    (inputState s).ranges = rangeSeries (inputRanges s) 0 (inputCount s) at view
  have geom : Geometry os.profile (linkedImage os.profile) k := entry.2.1
  by_cases run : validationPC s = 33
  · obtain ⟨m, copied, memory⟩ := result.compacted run
    change m.read8 = _ at copied
    rcases copyPC s run with ⟨success, positive⟩
    obtain ⟨first, tail, shape, _, _, takeEnd, room, offsetBound⟩ := nonzeroStateValid success positive
    let n := inputCount s - 1
    let ranges := inputRanges s
    let taken := inputTaken s
    let r := fun j => shifted taken.toNat (toRange (ranges j))
    have countNe : inputCount s ≠ 0 := by
      intro h
      rw [h] at view
      have contradiction := shape.symm.trans view.2.2
      simp [rangeSeries] at contradiction
    have countEq : inputCount s = n+1 := by dsimp [n]; omega
    have bound : n < 4 := by omega
    have rangeView : (inputState s).ranges = toRange (ranges 0) :: rangeSeries ranges 1 n := by
      rw [view.2.2, countEq]
      rfl
    have validInput : valid (inputState s) = true := by
      by_cases v : valid (inputState s) = true
      · exact v
      · simp [status, Bool.eq_false_iff.mpr v] at success
    rw [valid, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at validInput
    have prefixView : (ranges 0).1 = 0#64 ∧ taken.toNat ≤ (ranges 0).2.toNat := by
      have z := validInput.1.2
      simp only [contiguousPrefix, rangeView, List.head?_cons, Option.any_some, Bool.or_eq_true,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, toRange] at z
      rcases z with zero | first
      · omega
      · exact ⟨BitVec.eq_of_toNat_eq first.1, view.2.1 ▸ first.2⟩
    have laterView (j : Nat) (hi : j ≤ n) (jp : 0 < j) :
        taken.toNat ≤ (ranges j).1.toNat ∧ (ranges j).1.toNat < (ranges j).2.toNat := by
      have ord := validInput.1.1.2
      rw [rangeView] at ord
      have widths := validInput.1.1.1.2
      rw [rangeView, List.all_cons, Bool.and_eq_true] at widths
      have belongs : toRange (ranges j) ∈ rangeSeries ranges 1 n := by
        rw [rangeSeriesStartsOne]
        exact List.mem_map.mpr ⟨j-1, List.mem_range.mpr (by omega),
          by rw [show j-1+1 = j by omega]⟩
      exact laterRanges prefixView.2 ord widths.2 _ belongs
    have words (j : Nat) (hi : j ≤ n) :
        adjustedWords ranges taken j = (BitVec.ofNat 64 (r j).start, BitVec.ofNat 64 (r j).stop) := by
      have endBound : taken.toNat ≤ (ranges j).2.toNat := by
        by_cases empty : j = 0
        · simpa [empty] using prefixView.2
        · have h := laterView j hi (Nat.zero_lt_of_ne_zero empty)
          omega
      dsimp [r]
      rw [adjustedRange, adjustedWords, checkedWordSub _ _ endBound]
      by_cases empty : j = 0
      · subst j
        simp only [prefixView.1, BitVec.toNat_zero, Nat.zero_sub]
        rfl
      · rw [if_neg empty, checkedWordSub _ _ (laterView j hi (Nat.zero_lt_of_ne_zero empty)).1]
    have countWord : word m.read8 (offset k.space countOffset) = BitVec.ofNat 64 (n+1) := by
      rw [copied, unchangedCountWord geom _ _ _ (by omega), read64Layout]
      rw [← countEq]
      change s.cpu.mem.read64 (offset k.space countOffset) = BitVec.ofNat 64
        (s.cpu.mem.read64 (offset k.space countOffset)).toNat
      rw [BitVec.ofNat_toNat]
      rfl
    have metadata := metadataFold geom.spaceValid m taken ranges r n bound words countWord
    have rangesOut := rangeOutputSlots ranges n bound
      (show (inputState s).ranges = rangeSeries ranges 0 (n+1) by rw [← countEq]; exact view.2.2)
      success positive
    have bitEq : ((ranges 0).2-taken = 0#64) ↔ (inputState s).taken = (ranges 0).2.toNat := by
      rw [checkedWordSub _ _ prefixView.2, view.2.1, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      have bound := (ranges 0).2.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
      simp only [BitVec.toNat_zero]
      change (ranges 0).2.toNat-taken.toNat = 0 ↔ taken.toNat = (ranges 0).2.toNat
      have b := prefixView.2
      omega
    have origins : inputBase s + taken = BitVec.ofNat 64 (inputState s).base + BitVec.ofNat 64 (inputState s).taken := by
      rw [view.1, view.2.1, BitVec.ofNat_toNat, BitVec.ofNat_toNat]
      rfl
    have content := compactedPayload s.cpu.mem.read8 k.space k.block (input ▸ success)
      (input ▸ Nat.ne_of_gt positive)
    rw [input] at content
    have good : (status (inputState s) ≠ 0 || (inputState s).taken == 0) = false := by
      simp [success, Nat.ne_of_gt positive]
    have image : (compact (inputState s)).1 = 0 := by
      simp only [compact, good, Bool.false_eq_true, if_false]
    rw [result.statusWord, success]
    have baseWord : inputBase s + taken = BitVec.ofNat 64 (compact (inputState s)).2.base := by
      rw [content.2, origins, BitVec.ofNat_add]
    have retires : decide ((ranges 0).2-taken = 0#64) = decide ((inputState s).taken = (ranges 0).2.toNat) := by
      by_cases h : (ranges 0).2-taken = 0#64
      · simp [h, bitEq.mp h]
      · have no : ¬ (inputState s).taken = (ranges 0).2.toNat := fun z => h (bitEq.mpr z)
        simp only [decide_eq_false h, decide_eq_false no]
    have compactedBytes := congrArg Arm64.Memory.read8 memory
    dsimp only at metadata rangesOut
    have rows := rangesOut.2
    change _ = finalSlots (fun j => shifted (inputState s).taken (toRange (ranges j))) n _ at rows
    have rEq : (fun j => shifted (inputState s).taken (toRange (ranges j))) = r := by
      rw [view.2.1]
    rw [rEq] at rows
    rw [metadata, retires, ← rangesOut.1, ← rows, copied, baseWord] at compactedBytes
    rw [expected, input]
    dsimp only
    rw [image]
    rw [if_neg (by simp [Nat.ne_of_gt positive])]
    have fold (state : Bytes) (slots : List Range) :
        List.foldl (fun state i => encodeRange state k.space i (slots[i]?.getD ⟨0,0⟩))
          state (List.range slots.length) = rangedSlots k.space state 0 slots := by
      simpa only [Nat.zero_add] using rangedSlotsFold k.space state 0 slots
    rw [fold]
    congr 1
    rw [content.1]
    simpa only [headerView, view.2.1] using compactedBytes
  · rw [result.unchanged run, result.statusWord, expected, input]
    have early : status (inputState s) ≠ 0 ∨ (inputState s).taken = 0 := by
      by_cases code : status (inputState s) = 0
      · right
        by_cases empty : (inputState s).taken = 0
        · exact empty
        · exact False.elim (run (by simp [validationPC, code, empty]))
      · exact .inl code
    rcases early with bad | empty
    · simp [compact, bad]
    · simp [compact, empty]

end Quic.CrxCompact.ARM64
