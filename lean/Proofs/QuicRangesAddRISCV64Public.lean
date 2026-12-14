import Proofs.QuicRangesAddRISCV64Functional

noncomputable section

namespace Quic.RangesAdd.RISCV64

open Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load Event)
open Quic.CrxTouches.Registered (Obs Fits)

attribute [local irreducible] bytes listBytes
set_option maxHeartbeats 2000000

private structure Same (l k : Load .linuxRV) (c d : Invocation) : Prop where
  code : l.actualEntry = k.actualEntry
  list : c.list = d.list
  request : c.request = d.request
  count : activeCount c = activeCount d
  capacity : requestWord c 16 = requestWord d 16
  interval : incoming c = incoming d

variable {l k : Load .linuxRV} {c d : Invocation}

private theorem Same.site (p : Same l k c d) (i w : Nat) (data : List Event) :
    siteObs l i w data = siteObs k i w data := by
  simp only [siteObs, p.code]

private theorem Same.pointer (p : Same l k c d) (i : Nat) : slotPtr c i = slotPtr d i := by
  simp only [slotPtr, p.list]

private theorem Same.valid (p : Same l k c d) : validRequest c ↔ validRequest d := by
  change (_ ∧ _ ∧ (incoming c).start.toNat ≤ (incoming c).stop.toNat) ↔
    (_ ∧ _ ∧ (incoming d).start.toNat ≤ (incoming d).stop.toNat)
  simp only [p.count, p.capacity, p.interval]

private theorem Same.checks (p : Same l k c d) :
    validateTrace l c = validateTrace k d ∧ invalidTrace l c = invalidTrace k d := by
  have cap : capacityTrace l c = capacityTrace k d := by
    have h := p.capacity
    unfold requestWord at h
    unfold capacityTrace
    rw [h, p.request]
    simp only [p.site]
  have count : countCheckTrace l c = countCheckTrace k d := by
    simp only [countCheckTrace, p.site, p.list]
  have val : validateTrace l c = validateTrace k d := by
    simp only [validateTrace, cap, count, orderCheckTrace, p.request, p.site]
  refine ⟨val, ?_⟩
  unfold invalidTrace
  rw [p.capacity, p.count, cap, count, val, p.site, p.site]

private theorem Same.scans (p : Same l k c d) (i : Nat) :
    scanSelectedTrace l c i = scanSelectedTrace k d i := by
  have tests (a : Nat) (b : Bool) : scanTestTrace l c a b = scanTestTrace k d a b := by
    simp only [scanTestTrace, p.site, p.pointer]
  have scans (a n : Nat) : scanPrefixTrace l c a n = scanPrefixTrace k d a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [scanPrefixTrace, scanSkipTrace, tests, p.site, ih]
  simp only [scanSelectedTrace, scans, p.count, tests, p.pointer, p.site]

private theorem Same.success (p : Same l k c d) (i : Nat) :
    successTrace l c i = successTrace k d i := by
  simp only [successTrace, p.site, p.pointer, p.list]

private theorem Same.insertions (p : Same l k c d) (i : Nat) :
    insertTrace l c i = insertTrace k d i := by
  have shifts (n : Nat) : shiftTrace l c i n = shiftTrace k d i n := by
    induction n with
    | zero => simp only [shiftTrace, p.site]
    | succ n ih => simp only [shiftTrace, shiftRowTrace, insertRowTrace, p.site, p.pointer, ih]
  simp only [insertTrace, insertSetupTrace, p.site, p.count, shifts, p.success]

private theorem Same.splices (p : Same l k c d) (i j : Nat) (x y : Interval) :
    spliceTrace l c ⟨i,j,x⟩ = spliceTrace k d ⟨i,j,y⟩ := by
  have compact (a b n : Nat) : compactTrace l c a b n = compactTrace k d a b n := by
    induction n generalizing a b with
    | zero => simp only [compactTrace, p.site]
    | succ n ih =>
      simp only [compactTrace, compactIterationTrace, clampTrace, compactRowTrace,
        p.site, p.pointer, p.count, ih]
  simp only [spliceTrace, compactSetupTrace, p.site, p.count, p.success, compact]

private theorem Same.losses (p : Same l k c d) (i : Nat) (same : row c 3 = row d 3) :
    lossTrace l c i = lossTrace k d i := by
  simp only [lossTrace, lossDispatchTrace, lossEndpointTrace, lossCountTrace, chooseTrace,
    p.site, p.interval, p.pointer, same, lossSplice]
  rw [p.splices _ _ _ (hull (incoming d) (row d 3))]

private theorem Same.overlaps (p : Same l k c d) (i j : Nat) (hi : i < j) (hj : j ≤ activeCount c)
    (same : ∀ a, a < activeCount c → row c a = row d a) :
    overlapTrace l c i j = overlapTrace k d i j := by
  have test (a : Nat) : mergeTestTrace l c a = mergeTestTrace k d a := by
    simp only [mergeTestTrace, p.count, p.site, p.pointer]
  have merges (a n : Nat) (acc : Interval) (h : a + n ≤ activeCount c) :
      mergeSuffixTrace l c a acc n = mergeSuffixTrace k d a acc n := by
    induction n generalizing a acc with
    | zero => exact test a
    | succ n ih =>
      rw [mergeSuffixTrace, mergeSuffixTrace, ih _ _ (by omega)]
      simp only [test, mergeRowTrace, chooseTrace, p.site, p.pointer, same a (by omega)]
  unfold overlapTrace
  dsimp only
  rw [merges _ _ _ (by omega), p.splices _ _ _ (mergeFold d (i+1)
    (hull (incoming d) (row d i)) (j-(i+1)))]
  simp only [mergeSetupTrace, chooseTrace, p.site, p.interval, same i (by omega)]

theorem canonical_public (input : Entered registered l c) (layouts : layout l c = layout k d)
    (key : PublicInputs (bytes c c.state) (bytes d d.state) (layout l c)) :
    canonicalTrace l c = canonicalTrace k d := by
  have list : c.list = d.list := congrArg Layout.list layouts
  have request : c.request = d.request := congrArg Layout.request layouts
  have req : requestAt (bytes c c.state) c.request.toNat =
      requestAt (bytes d d.state) d.request.toNat := by
    rw [← request]
    exact key.1.symm
  have p : Same l k c d := by
    refine ⟨congrArg Layout.code layouts, list, request, ?_, ?_, ?_⟩
    · unfold activeCount
      rw [← list]
      exact key.2.1
    · have eq := congrArg Request.capacity req
      simp only [requestAt] at eq
      exact BitVec.eq_of_toNat_eq eq
    · have eq := congrArg Request.incoming req
      simp only [requestAt] at eq
      simp only [incoming, requestWord, Nat.add_zero]
      exact eq
  by_cases valid : validRequest c
  · have rows : active (bytes c c.state) c.list.toNat = active (bytes d d.state) d.list.toNat := by
      rw [← list]
      exact key.2.2 valid.1 valid.2.1
    have same (a : Nat) (h : a < activeCount c) : row c a = row d a := by
      have h₁ := active_pick c a h
      rw [rows, active_pick d a (by rwa [← p.count])] at h₁
      exact (Option.some.inj h₁).symm
    obtain ⟨front, middle, rest, parts, splice, _⟩ :=
      exactSplice_window (active (bytes c c.state) c.list.toNat) (incoming c)
        (input.2.activeOrder valid.1 valid.2.1)
    have len : (active (bytes c c.state) c.list.toNat).length = activeCount c := active_length _ _
    rw [parts, List.length_append, List.length_append] at len
    rw [canonicalTrace, canonicalTrace, if_pos valid, if_pos (p.valid.mp valid)]
    dsimp only
    rw [← rows, ← p.interval, splice]
    dsimp only
    have init : initTrace l = initTrace k := by simp only [initTrace, p.site]
    rw [p.checks.1, init, p.scans, ← p.count, ← p.capacity]
    split
    · rw [p.overlaps _ _ (by omega) (by omega) same]
    split
    · rw [p.insertions]
    split
    next cap =>
      have four : (requestWord c 16).toNat = 4 := by rw [cap]; decide
      rw [p.losses _ (same 3 (by omega))]
    · simp only [rejectAckTrace, p.site]
  · rw [canonicalTrace, canonicalTrace, if_neg valid, if_neg (mt p.valid.mpr valid), p.checks.2]

end Quic.RangesAdd.RISCV64
