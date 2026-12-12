import Proofs.QuicSigalgsOkARM64Walk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Quic.SigalgsOk.ARM64

open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

private theorem entryIndices (p : Public) : Indices (entryRows p) := by
  by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent <;>
    simp [Indices, entryRows, hs, hl, counted, bare, words]

private theorem validationIndices (p : Public) : Indices (validationRows p) := by
  simp [Indices, validationRows, readRow, bare, words]

private theorem storeIndices (p : Public) : Indices (storeRows p) := by
  simp [Indices, storeRows, outputRow, bare, words]

theorem storeEvents (p : Public) : (storeRows p).map Prod.snd = store p := rfl

theorem traceSplit (p : Public) :
    trace p = (entryRows p).map Prod.snd ++
      if guards p then (validationRows p).map Prod.snd ++
        (match p.bytes with
          | hi :: lo :: rest => if uint16 hi lo = rest.length then scanTrace p 2 rest else store p
          | _ => store p)
      else store p := by
  have h1 : 4 ≤ p.extent ↔ ¬p.extent < 4 := by omega
  have h2 : p.extent ≤ 65535 ↔ ¬65535 < p.extent := by omega
  by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent <;> by_cases hpar : p.extent % 2 = 0
  all_goals
    simp [trace, entryRows, validationRows, readRow, guards, counted, sites, bare, h1, h2, hs, hl, hpar]
  cases p.bytes with
  | nil => rfl
  | cons hi tail => cases tail <;> rfl

theorem wireOnGuardsFalse (p : Public) (lengthEq : p.bytes.length = p.extent)
    (h : ¬ guards p = true) : wireOffers p.bytes = false := by
  cases hs : p.bytes with
  | nil => rfl
  | cons hi tail =>
    cases tail with
    | nil => rfl
    | cons lo rest =>
      have hlen : p.extent = rest.length + 2 := by simp [hs] at lengthEq; omega
      have tests : (2 ≤ rest.length ∧ rest.length + 2 ≤ 65535 ∧ rest.length % 2 = 0) ↔
          (4 ≤ p.extent ∧ p.extent ≤ 65535 ∧ p.extent % 2 = 0) := by omega
      have hfail : ¬ (rest.length + 2 ≤ 65535 ∧ 2 ≤ rest.length ∧
          rest.length % 2 = 0 ∧ uint16 hi lo = rest.length) := by
        intro ⟨ma, mi, par, _⟩
        have ok := tests.mp ⟨mi, ma, par⟩
        simp [guards, ok] at h
      simp only [wireOffers, decide_eq_false hfail, Bool.false_and]

theorem checkedPlan (os : OS) (l : Load os.profile) (s : State) (entry : Loaded os l s) :
    let p := key (os := os) l s
    ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = trace p ∧
      t.pc = p.returnPC ∧ span t = 0 ∧
      t.mem = s.mem.write64 p.output (reference p.bytes).2 := by
  let p := key (os := os) l s
  change ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = trace p ∧
    t.pc = p.returnPC ∧ span t = 0 ∧ t.mem = s.mem.write64 p.output (reference p.bytes).2
  let head := entryRows p
  let v := along p.entry s head
  have h := checkEntry os l s entry
  change plan p.entry head s v ∧ v.mem = s.mem ∧ v.regs.regs 0#5 = p.span ∧
    v.regs.regs 2#5 = p.output ∧ v.regs.regs 3#5 = s.mem.read64 (count s) ∧
    v.regs.regs 7#5 = 0 ∧ v.regs.regs 30#5 = p.returnPC ∧
    v.pc = site p.entry (if guards p then 8 else 26) at h
  obtain ⟨hPlan, vm, vIn, vOut, vCount, vZero, vRet, vp⟩ := h
  have w : s.mem.canWrite p.output 8 = true := entry.outputWritable
  have len : p.bytes.length = p.extent := sliceLength _ _ _
  simp only [reference, reference_correct p.bytes]
  by_cases hgood : guards p = true
  · have ⟨lower, upper, parity⟩ : 4 ≤ p.extent ∧ p.extent ≤ 65535 ∧ p.extent % 2 = 0 := by
      simpa only [guards, decide_eq_true_eq] using hgood
    have rd (j : Nat) (hj : j < p.extent) : v.mem.canRead (address p.span j) 1 = true := by
      rw [vm]; exact entry.spanReadable j hj
    have vlen : (v.regs.regs 3#5).toNat = p.extent := congrArg BitVec.toNat vCount
    let middle := validationRows p
    let u := along p.entry v middle
    let hi := UInt8.ofBitVec (s.mem.read8 (address p.span 0))
    let lo := UInt8.ofBitVec (s.mem.read8 (address p.span 1))
    let rest := slice s.mem.read8 (address p.span 2) (p.extent-2)
    have bytes : p.bytes = hi :: lo :: rest := by
      have hge : p.extent - 2 + 2 = p.extent := by omega
      change slice s.mem.read8 p.span p.extent = _
      rw [← hge, sliceFirst]
      simp [hi, lo, rest, address, hge]
    have vl := checkValidation p v (by simpa [hgood] using vp)
      vIn vOut vRet vZero vlen lower (rd 0 (by omega)) (rd 1 (by omega))
    change plan p.entry middle v u ∧ u.mem = v.mem ∧ u.regs.regs 2#5 = p.output ∧
      u.regs.regs 7#5 = 0 ∧ u.regs.regs 30#5 = p.returnPC ∧ _ at vl
    obtain ⟨mPlan, um, uOut, uZero, uRet, route⟩ := vl
    rw [vm] at um route
    change (if uint16 hi lo = p.extent - 2 then ScanStart p u 0 (p.extent-2)
      else u.pc = site p.entry 26) at route
    by_cases sameLength : uint16 hi lo = p.extent - 2
    · rw [if_pos sameLength] at route
      obtain ⟨rows, t, run, idx, events, pc, status, mem⟩ :=
        scan p u 0 (p.extent-2) route (by omega) (by omega) (by omega) (by omega)
        (by rw [um]; exact entry.spanReadable) (um ▸ w)
      have sliceEq : slice u.mem.read8 (address p.span (0+2)) (p.extent-2) = rest := by
        simp [um, rest]
      rw [sliceEq] at events mem
      refine ⟨head ++ (middle ++ rows), t, appendPlan hPlan (appendPlan mPlan run),
        (entryIndices p).append ((validationIndices p).append idx), ?_, pc, status, ?_⟩
      · simp [head, middle, traceSplit, hgood, bytes, rest, sameLength, events]
      · have bound : p.extent - 2 + 2 ≤ 65535 := by omega
        have min : 2 ≤ p.extent - 2 := by omega
        have even : (p.extent - 2) % 2 = 0 := by omega
        have bound' : p.extent - 2 ≤ 65533 := by omega
        simpa [um, bytes, wireOffers, rest, bound, bound', min, even, sameLength] using mem
    · rw [if_neg sameLength] at route
      obtain ⟨run, pc, status, mem⟩ := finish p u route uOut (um ▸ w) uRet
      refine ⟨head ++ (middle ++ storeRows p), _, appendPlan hPlan (appendPlan mPlan run),
        (entryIndices p).append ((validationIndices p).append (storeIndices p)), ?_, pc, status, ?_⟩
      · simp [head, middle, traceSplit, hgood, bytes, rest, sameLength, storeEvents]
      · have zero : u.readReg64 r7 = 0 := uZero
        simpa [um, bytes, wireOffers, rest, sameLength, zero] using mem
  · rw [if_neg hgood] at vp
    obtain ⟨run, pc, status, mem⟩ := finish p v vp vOut (vm ▸ w) vRet
    refine ⟨head ++ storeRows p, _, appendPlan hPlan run,
      (entryIndices p).append (storeIndices p), ?_, pc, status, ?_⟩
    · simp [head, traceSplit, hgood, storeEvents]
    · have zero : v.readReg64 r7 = 0 := vZero
      simpa [vm, wireOnGuardsFalse p len hgood, zero] using mem

end Quic.SigalgsOk.ARM64
