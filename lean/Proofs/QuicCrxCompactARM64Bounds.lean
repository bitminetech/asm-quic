import Proofs.QuicCrxCompactARM64Trace

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192

theorem firstVerdictLimit (lo hi taken : Word) : (firstVerdict lo hi taken).1 ≤ 14 := by
  unfold firstVerdict
  split <;> (try decide)
  split <;> (try decide)
  split <;> (try decide)
  split <;> decide

theorem tailPlanLimit (base taken last : Word) : (tailPlan base taken last).1 ≤ 33 := by
  unfold tailPlan
  split <;> (try decide)
  split <;> (try decide)
  split <;> (try decide)
  split <;> (try decide)
  split <;> decide

theorem scanLoopTraceLength (base : Word) (slot : Nat → Word) (ranges : Nat → Word × Word)
    (i : Nat) (cur : Word) (n : Nat) : (scanLoopTrace base slot ranges i cur n).length ≤ 9*n+2 := by
  induction n generalizing i cur with
  | zero => simp [scanLoopTrace]
  | succ n ih =>
    simp only [scanLoopTrace, List.length_append, List.length_cons, List.length_nil]
    split
    · simp <;> omega
    · simp only [List.length_append, List.length_cons, List.length_nil]
      split
      · simp <;> omega
      · simp only [List.length_append, List.length_cons, List.length_nil]
        have h := ih (i+1) (ranges (i+1)).2
        omega

theorem guardTraceLength (base space taken : Word) (ranges : Nat → Word × Word) (n : Nat)
    (hn : n ≤ 4) : (rangesGuardTrace base space taken ranges n).length ≤ 38 := by
  cases n with
  | zero => simp [rangesGuardTrace]
  | succ n =>
    have small := firstVerdictLimit (ranges 0).1 (ranges 0).2 taken
    simp only [rangesGuardTrace, firstScanTrace, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_range]
    split
    · simp only [List.length_cons]
      have scan := scanLoopTraceLength base (slotAt space) ranges 0 (ranges 0).2 n
      omega
    · simp <;> omega

theorem validationTraceLength (s : State) (base : Word) (hn : inputCount s ≤ 4) :
    (validationTrace base s).length ≤ 53 := by
  unfold validationTrace
  simp only [List.length_append, headerTrace, List.length_cons, List.length_nil]
  have scan := guardTraceLength base (reg s.cpu 0#5) (inputTaken s) (inputRanges s) (inputCount s) hn
  split
  · simp <;> omega
  · rename_i last found
    simp only [tailTraceFor, List.length_map, List.length_range]
    have tail := tailPlanLimit (inputBase s) (inputTaken s) last
    omega

theorem shiftTraceLength (base : Word) (slot : Nat → Word) (i n : Nat) :
    (shiftTailTrace base slot i n).length = 7*n+2 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [shiftTailTrace, shiftIteration, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem slideTraceLength (base : Word) (slot : Nat → Word) (i n : Nat) :
    (slideTailTrace base slot i n).length = 5*n+1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [slideTailTrace, slideTrace, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem retireTraceLength (base space first : Word) (n : Nat) :
    (retireRangesTrace base space first n).length ≤ 5*n+6 := by
  by_cases h : first = 0#64
  · simp only [retireRangesTrace, retireTrace, decide_eq_true h, if_true, if_pos h,
      List.length_append, List.length_cons, List.length_nil, slideTraceLength]
    omega
  · simp only [retireRangesTrace, retireTrace, decide_eq_false h, Bool.false_eq_true, if_false,
      if_neg h, List.length_append, List.length_cons, List.length_nil]
    omega

theorem compactTraceLength (k : Public) (taken last first : Word) (n : Nat) (hn : n < 4) :
    (compactPhaseTrace k taken last first n).length ≤ 58 + 6*(last.toNat-taken.toNat) := by
  simp only [compactPhaseTrace, publishCopyTrace, publishTrace, copyTraceLength, shiftRangesTrace,
    shiftFirstTrace, shiftTraceLength, List.length_append, List.length_cons, List.length_nil, returnTrace]
  have slide := retireTraceLength k.entry k.space (first-taken) n
  omega

theorem checkedTraceBound {os : OS} {l : Load os.profile} {s : State} (count : inputCount s ≤ 4) :
    (checkedTrace (key l s) s).length ≤ 128 + 7*moved s.cpu.mem.read8 (key l s) := by
  unfold checkedTrace
  rw [List.length_append]
  have validation := validationTraceLength s l.actualEntry count
  split
  · rename_i yes
    obtain ⟨code, positive⟩ := copyPC s yes
    obtain ⟨a, tail, shape, h1, h2, takeEnd, room, origin⟩ := nonzeroStateValid code positive
    have next := compactTraceLength (key l s) (inputTaken s)
      (BitVec.ofNat 64 (endOf (inputState s).ranges)) ((inputRanges s) 0).2 (inputCount s-1) (by omega)
    have view := decodedHeader s.cpu.mem (key l s).space (key l s).block count
    have take : (inputState s).taken = (inputTaken s).toNat := view.2.1
    have length : (BitVec.ofNat 64 (endOf (inputState s).ranges)).toNat - (inputTaken s).toNat =
        moved s.cpu.mem.read8 (key l s) := by
      unfold moved
      change _ = if status (inputState s) = 0 ∧ (inputState s).taken ≠ 0 then _ else _
      rw [if_pos ⟨code, Nat.ne_of_gt positive⟩, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      · change endOf (inputState s).ranges - (inputTaken s).toNat = endOf (inputState s).ranges - (inputState s).taken
        rw [take]
        try rfl
      · unfold capacity at room
        omega
    rw [length] at next
    apply Nat.le_trans (Nat.add_le_add validation next)
    omega
  · change (validationTrace l.actualEntry s).length + 2 ≤ _
    omega

end Quic.CrxCompact.ARM64
