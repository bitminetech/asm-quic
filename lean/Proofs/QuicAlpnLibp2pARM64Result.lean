import Proofs.QuicAlpnLibp2pARM64Walk

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Quic.AlpnLibp2p.ARM64

open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

private theorem entryIndices (p : Public) : Indices (entryRows p) := by
  by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent <;>
    simp [Indices, entryRows, hs, hl, counted, bare, words]

private theorem validationIndices (p : Public) : Indices (validationRows p) := by
  simp [Indices, validationRows, readRow, bare, words]

theorem storeEvents (p : Public) : (storeRows p).map Prod.snd = store p := rfl

theorem traceSplit (p : Public) :
    trace p = (entryRows p).map Prod.snd ++
      if guards p then (validationRows p).map Prod.snd ++
        (match p.bytes with
          | hi :: lo :: rest => if uint16 hi lo = rest.length then
              event p 14 :: scanTrace p rest.length 2 rest else reject p
          | _ => reject p)
      else reject p := by
  have h1 : 4 ≤ p.extent ↔ ¬p.extent < 4 := by omega
  have h2 : p.extent ≤ 65535 ↔ ¬65535 < p.extent := by omega
  by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent <;>
    simp [trace, entryRows, validationRows, readRow, guards, counted, sites, bare, h1, h2, hs, hl] <;> rfl

theorem wireOnGuardsFalse (p : Public) (lengthEq : p.bytes.length = p.extent)
    (h : ¬ guards p = true) : wireOffers p.bytes = false := by
  cases hs : p.bytes with
  | nil => rfl
  | cons hi tail =>
    cases tail with
    | nil => rfl
    | cons lo rest =>
      have hlen : p.extent = rest.length + 2 := by simp [hs] at lengthEq; omega
      have hfail : ¬ (rest.length ≤ 65533 ∧ 2 ≤ rest.length ∧ uint16 hi lo = rest.length) := by
        intro ⟨max, min, _⟩
        have ok : 4 ≤ p.extent ∧ p.extent ≤ 65535 := by omega
        simp [guards, ok] at h
      simp [wireOffers, hfail]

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
    v.pc = site p.entry (if guards p then 7 else 46) at h
  obtain ⟨hPlan, vm, vIn, vOut, vCount, vZero, vRet, vp⟩ := h
  have w : s.mem.canWrite p.output 8 = true := entry.outputWritable
  have len : p.bytes.length = p.extent := sliceLength _ _ _
  simp only [reference, reference_correct p.bytes]
  by_cases hgood : guards p = true
  · have ⟨lower, upper⟩ : 4 ≤ p.extent ∧ p.extent ≤ 65535 := by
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
      u.regs.regs 7#5 = 0 ∧ u.regs.regs 30#5 = p.returnPC ∧
      u.regs.regs 0#5 = p.span ∧ u.regs.regs 3#5 = BitVec.ofNat 64 (p.extent-2) ∧ _ at vl
    obtain ⟨mPlan, um, uOut, uZero, uRet, input, remaining, route⟩ := vl
    rw [vm] at um route
    change u.pc = site p.entry (if uint16 hi lo = p.extent - 2 then 14 else 46) at route
    by_cases sameLength : uint16 hi lo = p.extent - 2
    · rw [if_pos sameLength] at route
      let start := scalar p.entry u 14
      have step : plan p.entry [bare p 14] u start := by
        simp [plan, bare, observe, instructions, event, allowed, start, route]
      have idx : Indices [bare p 14] := by simp [Indices, words, bare]
      have startMem : start.mem = s.mem := um
      have cursor : Cursor p start 2 (p.extent-2) false := by
        exact ⟨congrArg (fun a => address a 2) input, remaining, uOut, uRet, uZero⟩
      obtain ⟨rows, t, run, si, events, pc, status, mem⟩ :=
        scanRun p start (p.extent-2) 2 (p.extent-2) false (by omega) (by omega) (by omega)
          rfl cursor (by rw [startMem]; intro j hj hj'; exact entry.spanReadable j (by change j < p.extent; omega)) (startMem ▸ w)
      have sliceEq : slice start.mem.read8 (address p.span 2) (p.extent-2) = rest := by
        rw [startMem]
      change rows.map Prod.snd = scanTrace p (p.extent-2) 2
        (slice start.mem.read8 (address p.span 2) (p.extent-2)) at events
      change t.mem = start.mem.write64 p.output
        (flag (((scan (p.extent-2) (slice start.mem.read8 (address p.span 2) (p.extent-2))).map
          (false || ·)).getD false)) at mem
      rw [sliceEq] at events mem
      refine ⟨head ++ (middle ++ ([bare p 14] ++ rows)), t,
        appendPlan hPlan (appendPlan mPlan (appendPlan step run)),
        (entryIndices p).append ((validationIndices p).append (idx.append si)), ?_, pc, status, ?_⟩
      · simp [head, middle, traceSplit, hgood, bytes, rest, sameLength, events, bare]
      · have hmin : 2 ≤ p.extent - 2 := by omega
        have hmax : p.extent - 2 ≤ 65533 := by omega
        simpa [startMem, bytes, wireOffers, rest, hmin, hmax, sameLength, flag] using mem
    · rw [if_neg sameLength] at route
      obtain ⟨rows, t, run, ri, events, pc, status, mem⟩ := rejectRun p u route uOut uRet (um ▸ w)
      refine ⟨head ++ (middle ++ rows), t, appendPlan hPlan (appendPlan mPlan run),
        (entryIndices p).append ((validationIndices p).append ri), ?_, pc, status, ?_⟩
      · simp [head, middle, traceSplit, hgood, bytes, rest, sameLength, events]
      · simpa [um, bytes, wireOffers, rest, sameLength] using mem
  · rw [if_neg hgood] at vp
    obtain ⟨rows, t, run, ri, events, pc, status, mem⟩ := rejectRun p v vp vOut vRet (vm ▸ w)
    refine ⟨head ++ rows, t, appendPlan hPlan run, (entryIndices p).append ri, ?_, pc, status, ?_⟩
    · simp [head, traceSplit, hgood, events]
    · simpa [vm, wireOnGuardsFalse p len hgood] using mem

end Quic.AlpnLibp2p.ARM64
