import Proofs.QuicRangesAddRISCV64Functional

noncomputable section

namespace Quic.RangesAdd.RISCV64

open Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load Event)
open Quic.CrxTouches.Registered (Obs Fits)

attribute [local irreducible] bytes listBytes
set_option maxHeartbeats 2000000

def CheckedTrace (l : Load .linuxRV) (c : Invocation) (xs : List Obs) (n : Nat) : Prop :=
  xs.length ≤ n ∧ ∀ o ∈ xs, safe .linuxRV image (bytes c c.state) (layout l c) o.fetch ∧
    ∀ e ∈ o.data, safe .linuxRV image (bytes c c.state) (layout l c) e

variable {l : Load .linuxRV} {c : Invocation} {xs ys : List Obs} {m n : Nat}

private theorem CheckedTrace.join (x : CheckedTrace l c xs m) (y : CheckedTrace l c ys n) :
    CheckedTrace l c (xs ++ ys) (m+n) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add x.1 y.1, ?_⟩
  intro o h
  exact (List.mem_append.mp h).elim (x.2 o) (y.2 o)

private theorem CheckedTrace.grow (x : CheckedTrace l c xs m) (h : m ≤ n) :
    CheckedTrace l c xs n := ⟨Nat.le_trans x.1 h, x.2⟩

private theorem emptyTrace : CheckedTrace l c [] n := ⟨Nat.zero_le _, by simp⟩

private theorem nextSite (input : Entered registered l c) {off w : Nat} {data : List Event}
    (site : off ∈ offsets) (width : 0 < w ∧ w ≤ 4)
    (access : ∀ e ∈ data, safe .linuxRV image (bytes c c.state) (layout l c) e)
    (tail : CheckedTrace l c xs n) :
    CheckedTrace l c (siteObs l off w data :: xs) (n+1) := by
  refine ⟨Nat.succ_le_succ tail.1, ?_⟩
  intro o h
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨site_fetch_safe input.2 off w site width data, access⟩
  exact tail.2 o h

private theorem fitsWord {r : Region} (valid : r.Valid) (offset : Nat)
    (within : offset + 8 ≤ r.size) :
    Fits r ⟨.read, r.base + BitVec.ofNat 64 offset, 8⟩ := by
  have extent : r.base.toNat + r.size ≤ 2^64 := valid
  change r.base.toNat ≤ (r.base + BitVec.ofNat 64 offset).toNat ∧
    (r.base + BitVec.ofNat 64 offset).toNat + 8 ≤ r.base.toNat + r.size
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + offset < 2^64)]
  omega

private theorem requestSafe (input : Entered registered l c) (off : Nat) (h : off + 8 ≤ 24) :
    safe .linuxRV image (bytes c c.state) (layout l c)
      ⟨.read, c.request + BitVec.ofNat 64 off, 8⟩ :=
  ⟨by change 0 < 8; decide, .inr (.inl (fitsWord input.2.request off h))⟩

private theorem headerFits (_input : Entered registered l c) :
    Fits (listLoan (bytes c c.state) (layout l c)) ⟨.read, c.list, 1⟩ := by
  change c.list.toNat ≤ c.list.toNat ∧ c.list.toNat + 1 ≤ c.list.toNat + listBytes _ _
  refine ⟨Nat.le_refl _, Nat.add_le_add_left ?_ _⟩
  unfold listBytes
  dsimp only
  split <;> simp [RangesRemove.listSize] <;> omega

private theorem slotFits (input : Entered registered l c) (v : validRequest c)
    (i off : Nat) (h : i < (requestWord c 16).toNat) (ho : off ≤ 8) :
    Fits (listLoan (bytes c c.state) (layout l c))
      ⟨.read, slotPtr c i + BitVec.ofNat 64 off, 8⟩ := by
  unfold slotPtr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply fitsWord input.2.list (8 + 16 * i + off)
  change _ ≤ listBytes (bytes c c.state) (layout l c)
  unfold listBytes
  dsimp only
  have supported : RangesRemove.supportedCapacity
      (requestAt (bytes c c.state) (layout l c).request.toNat).capacity := v.1
  unfold RangesRemove.supportedCapacity at supported
  rw [if_pos supported]
  change _ ≤ 8 + 16 * (requestWord c 16).toNat
  omega

private theorem slotRead (input : Entered registered l c) (v : validRequest c)
    (i off : Nat) (h : i < (requestWord c 16).toNat) (ho : off ≤ 8) :
    safe .linuxRV image (bytes c c.state) (layout l c)
      ⟨.read, slotPtr c i + BitVec.ofNat 64 off, 8⟩ :=
  ⟨by change 0 < 8; decide, .inl (slotFits input v i off h ho)⟩

private theorem slotWrite (input : Entered registered l c) (v : validRequest c)
    (i off : Nat) (h : i < (requestWord c 16).toNat) (ho : off ≤ 8) :
    safe .linuxRV image (bytes c c.state) (layout l c)
      ⟨.write, slotPtr c i + BitVec.ofNat 64 off, 8⟩ :=
  ⟨by change 0 < 8; decide, slotFits input v i off h ho⟩

private theorem headRead (input : Entered registered l c) :
    safe .linuxRV image (bytes c c.state) (layout l c) ⟨.read, c.list, 1⟩ :=
  ⟨by change 0 < 1; decide, .inl (headerFits input)⟩

private theorem headWrite (input : Entered registered l c) :
    safe .linuxRV image (bytes c c.state) (layout l c) ⟨.write, c.list, 1⟩ :=
  ⟨by change 0 < 1; decide, headerFits input⟩

local macro "sites" inp:ident : tactic =>
  `(tactic| repeat' first
    | exact emptyTrace
    | refine nextSite $inp (by decide +kernel) (by decide) (by intro e h; exact False.elim (List.not_mem_nil h)) ?_
    | refine nextSite $inp (by decide +kernel) (by decide) ?_ ?_)

private theorem validationBounds (input : Entered registered l c) :
    CheckedTrace l c (validateTrace l c) 10 ∧ CheckedTrace l c (invalidTrace l c) 12 := by
  have cap : CheckedTrace l c (capacityTrace l c) 5 := by
    unfold capacityTrace
    split <;> simp only [List.cons_append, List.nil_append] <;> sites input
    all_goals simp only [List.forall_mem_singleton]; exact requestSafe input 16 (by decide)
  have count : CheckedTrace l c (countCheckTrace l c) 2 := by
    unfold countCheckTrace
    sites input
    simp only [List.forall_mem_singleton]
    exact headRead input
  have order : CheckedTrace l c (orderCheckTrace l c) 3 := by
    unfold orderCheckTrace
    sites input
    · simp only [List.forall_mem_singleton]; exact requestSafe input 8 (by decide)
    · simp only [List.forall_mem_singleton]
      simpa only [BitVec.add_zero] using requestSafe input 0 (by decide)
  have all : CheckedTrace l c (validateTrace l c) 10 := (cap.join count).join order
  refine ⟨all, ?_⟩
  unfold invalidTrace
  have suffix : CheckedTrace l c [siteObs l 238 2, siteObs l 240 2] 2 := by sites input
  split
  · exact (cap.join suffix).grow (by decide)
  split
  · exact ((cap.join count).join suffix).grow (by decide)
  exact all.join suffix

private theorem successBound (input : Entered registered l c) (v : validRequest c)
    (i : Nat) (hi : i < (requestWord c 16).toNat) :
    CheckedTrace l c (successTrace l c i) 5 := by
  unfold successTrace
  sites input
  · simp only [List.forall_mem_singleton]
    simpa only [BitVec.add_zero] using slotWrite input v i 0 hi (by decide)
  · simp only [List.forall_mem_singleton]; exact slotWrite input v i 8 hi (by decide)
  · simp only [List.forall_mem_singleton]; exact headWrite input

private theorem scanBound (input : Entered registered l c) (v : validRequest c)
    (i : Nat) (hi : i ≤ activeCount c) :
    CheckedTrace l c (initTrace l ++ scanSelectedTrace l c i) 38 := by
  have fits := v.2.1
  have limit : activeCount c ≤ 6 := by
    rcases v.1 with h|h <;> omega
  have test (j : Nat) (hj : j < activeCount c) :
      CheckedTrace l c (scanTestTrace l c j false) 3 := by
    simp only [scanTestTrace, Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
    sites input
    simp only [List.forall_mem_singleton]
    exact slotRead input v j 8 (by omega) (by decide)
  have scans (j n : Nat) (h : j+n ≤ activeCount c) :
      CheckedTrace l c (scanPrefixTrace l c j n) (5 * n) := by
    induction n generalizing j with
    | zero => rw [scanPrefixTrace]; exact emptyTrace
    | succ n ih =>
      have increment : CheckedTrace l c [siteObs l 54 2, siteObs l 56 2] 2 := by sites input
      rw [scanPrefixTrace, scanSkipTrace]
      exact (((test j (by omega)).join increment).join (ih _ (by omega))).grow (by omega)
  have init : CheckedTrace l c (initTrace l) 3 := by unfold initTrace; sites input
  have start := scans 0 i (by omega)
  unfold scanSelectedTrace
  split
  · have finish : CheckedTrace l c (scanTestTrace l c i true) 1 := by
      simp only [scanTestTrace, if_true, List.append_nil]
      sites input
    exact (init.join (start.join finish)).grow (by omega)
  · have extra : CheckedTrace l c
        [siteObs l 58 4 [⟨.read, slotPtr c i, 8⟩], siteObs l 62 4] 2 := by
      sites input
      simp only [List.forall_mem_singleton]
      simpa only [BitVec.add_zero] using slotRead input v i 0 (by omega) (by decide)
    exact (init.join (start.join ((test i (by omega)).join extra))).grow (by omega)

private theorem shiftBound (input : Entered registered l c) (v : validRequest c)
    (i : Nat) (hi : i ≤ activeCount c) (room : activeCount c < (requestWord c 16).toNat) :
    CheckedTrace l c (insertTrace l c i) 51 := by
  have limit : activeCount c ≤ 6 := by rcases v.1 with h|h <;> omega
  have shifts (n : Nat) (hn : i+n ≤ activeCount c) :
      CheckedTrace l c (shiftTrace l c i n) (7 * n + 1) := by
    induction n with
    | zero => rw [shiftTrace]; sites input
    | succ n ih =>
      have rowBound : CheckedTrace l c (shiftRowTrace l c (i+n)) 7 := by
        simp only [shiftRowTrace, insertRowTrace, List.cons_append, List.nil_append]
        sites input
        all_goals simp only [List.forall_mem_singleton]
        · exact slotRead input v _ 0 (by omega) (by decide)
        · exact slotRead input v _ 8 (by omega) (by decide)
        · exact slotWrite input v _ 0 (by omega) (by decide)
        · exact slotWrite input v _ 8 (by omega) (by decide)
      rw [shiftTrace]
      exact (rowBound.join (ih (by omega))).grow (by omega)
  have setup : CheckedTrace l c (insertSetupTrace l) 3 := by unfold insertSetupTrace; sites input
  exact (((setup.join (shifts (activeCount c - i) (by omega))).join
    (successBound input v i (by omega)))).grow (by omega)

private theorem spliceBound (input : Entered registered l c) (v : validRequest c)
    (s : Splice) (hi : s.first < activeCount c) :
    CheckedTrace l c (spliceTrace l c s) 68 := by
  have fits := v.2.1
  have limit : activeCount c ≤ 6 := by rcases v.1 with h|h <;> omega
  have moves (src dst n : Nat) (hn : dst + n ≤ activeCount c) :
      CheckedTrace l c (compactTrace l c src dst n) (10 * n + 1) := by
    induction n generalizing src dst with
    | zero => rw [compactTrace]; sites input
    | succ n ih =>
      have srcFits : min src (activeCount c - 1) < (requestWord c 16).toNat := by omega
      have step : CheckedTrace l c (compactIterationTrace l c src dst) 10 := by
        unfold compactIterationTrace clampTrace compactRowTrace
        split <;> simp only [List.cons_append, List.nil_append] <;> sites input
        all_goals simp only [List.forall_mem_singleton]
        all_goals first
          | exact slotRead input v _ 0 srcFits (by decide)
          | exact slotRead input v _ 8 srcFits (by decide)
          | exact slotWrite input v dst 0 (by omega) (by decide)
          | exact slotWrite input v dst 8 (by omega) (by decide)
      rw [compactTrace]
      exact (step.join (ih _ _ (by omega))).grow (by omega)
  have setup : CheckedTrace l c [siteObs l 186 4, siteObs l 190 4] 2 := by sites input
  have finish := successBound input v s.first (by omega)
  unfold spliceTrace compactSetupTrace
  split
  · rw [List.append_nil]; exact (setup.join finish).grow (by decide)
  · exact ((setup.join (moves _ _ _ (by omega))).join finish).grow (by omega)

private theorem lossBound (input : Entered registered l c) (v : validRequest c)
    (i : Nat) (h : activeCount c = 4) : CheckedTrace l c (lossTrace l c i) 84 := by
  have fits := v.2.1
  have beginLoss : CheckedTrace l c (lossDispatchTrace l i) 5 := by
    unfold lossDispatchTrace
    split <;> simp only [List.cons_append, List.nil_append] <;> sites input
  have endpoints : CheckedTrace l c (lossEndpointTrace l c) 6 := by
    unfold lossEndpointTrace chooseTrace
    split <;> split <;> simp only [List.cons_append, List.nil_append] <;> sites input
    all_goals simp only [List.forall_mem_singleton]
    all_goals first
      | exact slotRead input v 3 8 (by omega) (by decide)
      | simpa only [BitVec.add_zero] using slotRead input v 3 0 (by omega) (by decide)
  have count : CheckedTrace l c (lossCountTrace l) 5 := by unfold lossCountTrace; sites input
  exact ((beginLoss.join endpoints).join count).join
    (spliceBound input v (lossSplice c i) (by change min i 3 < activeCount c; omega))

private theorem overlapBound (input : Entered registered l c) (v : validRequest c)
    (i j : Nat) (h : i < j) (hj : j ≤ activeCount c) :
    CheckedTrace l c (overlapTrace l c i j) 130 := by
  have fits := v.2.1
  have limit : activeCount c ≤ 6 := by rcases v.1 with hh|hh <;> omega
  have setup : CheckedTrace l c (mergeSetupTrace l c i) 5 := by
    unfold mergeSetupTrace chooseTrace
    split <;> split <;> simp only [List.cons_append, List.nil_append] <;> sites input
  have test (a : Nat) (ha : a ≤ activeCount c) : CheckedTrace l c (mergeTestTrace l c a) 3 := by
    unfold mergeTestTrace
    split <;> simp only [List.cons_append, List.nil_append] <;> sites input
    simp only [List.forall_mem_singleton]
    simpa only [BitVec.add_zero] using slotRead input v a 0 (by omega) (by decide)
  have merges (a n : Nat) (acc : Interval) (hn : a + n ≤ activeCount c) :
      CheckedTrace l c (mergeSuffixTrace l c a acc n) (9 * n + 3) := by
    induction n generalizing a acc with
    | zero => rw [mergeSuffixTrace]; exact test a (by omega)
    | succ n ih =>
      have rowBound : CheckedTrace l c (mergeRowTrace l c a acc) 6 := by
        unfold mergeRowTrace chooseTrace
        split <;> simp only [List.cons_append, List.nil_append] <;> sites input
        all_goals simp only [List.forall_mem_singleton]; exact slotRead input v a 8 (by omega) (by decide)
      rw [mergeSuffixTrace]
      exact (((test a (by omega)).join rowBound).join (ih _ _ (by omega))).grow (by omega)
  unfold overlapTrace
  dsimp only
  exact ((setup.join (merges _ _ _ (by omega))).join
    (spliceBound input v _ (by change i < activeCount c; omega))).grow (by omega)

theorem canonical_bounds (l : Load .linuxRV) (c : Invocation) (input : Entered registered l c) :
    CheckedTrace l c (canonicalTrace l c) 256 := by
  obtain ⟨validated, rejected⟩ := validationBounds input
  unfold canonicalTrace
  split
  next v =>
    dsimp only
    obtain ⟨front, middle, rest, pieces, splice, _⟩ :=
      exactSplice_window (active (bytes c c.state) c.list.toNat) (incoming c)
        (input.2.activeOrder v.1 v.2.1)
    have len : (active (bytes c c.state) c.list.toNat).length = activeCount c := active_length _ _
    rw [pieces, List.length_append, List.length_append] at len
    rw [splice]
    dsimp only
    have lead := validated.join (scanBound input v front.length (by omega))
    split
    · exact (lead.join (overlapBound input v _ _ (by omega) (by omega))).grow (by decide)
    split
    · exact (lead.join (shiftBound input v _ (by omega) (by omega))).grow (by decide)
    split
    next cap =>
      have fits := v.2.1
      have four : (requestWord c 16).toNat = 4 := by rw [cap]; decide
      exact (lead.join (lossBound input v _ (by omega))).grow (by decide)
    · have ack : CheckedTrace l c (rejectAckTrace l) 5 := by unfold rejectAckTrace; sites input
      exact (lead.join ack).grow (by decide)
  · exact rejected.grow (by decide)

end Quic.RangesAdd.RISCV64
