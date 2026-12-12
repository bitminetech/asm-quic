import Proofs.QuicSigalgsOkX86_64Paths
import Proofs.QuicSigalgsOkReference

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Quic.SigalgsOk.X86_64

open X86
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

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

theorem checkedPlan (os : OS) (l : Load os.profile) (s : Cpu) (entry : Loaded os l s) :
    let p := key (os := os) l s
    ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = trace p ∧
      t.rip = p.returnPC ∧ t.regs.rax = 0 ∧ t.regs.rsp = p.stack + 8 ∧
      t.mem = s.mem.writeSize .q p.output (reference p.bytes).2 := by
  let p := key (os := os) l s
  change ∃ rows t, plan p.entry rows s t ∧ Indices rows ∧ rows.map Prod.snd = trace p ∧
    t.rip = p.returnPC ∧ t.regs.rax = 0 ∧ t.regs.rsp = p.stack + 8 ∧ t.mem = s.mem.writeSize .q p.output (reference p.bytes).2
  let head := entryRows p
  let v := along p.entry s head
  have h := checkEntry os l s entry
  change plan p.entry head s v ∧ v.mem = s.mem ∧ v.regs.rdi = p.span ∧
    v.regs.rdx = p.output ∧ v.regs.r8 = extent s ∧
    v.regs.rax = 0 ∧ v.regs.rsp = p.stack ∧
    v.rip = address p.entry (if guards p then 29 else 84) at h
  obtain ⟨hPlan, vm, vIn, vOut, vCount, vZero, vRet, vp⟩ := h
  have ret : s.mem.readSize .q p.stack = p.returnPC := entry.returnWord
  have stackSize : os.profile.stack = 8 := by cases os <;> rfl
  have separate : ∀ i < 8, ∀ j < 8, address p.stack i ≠ address p.output j := by
    intro i hi j hj same
    apply entry.geometry.separatedStack (address p.output j)
    · have valid := entry.geometry.outputValid
      change p.output.toNat + 8 ≤ 2^64 at valid
      change p.output.toNat ≤ (address p.output j).toNat ∧
        (address p.output j).toNat < p.output.toNat + 8
      have small : j < 2^64 := by omega
      have fit : p.output.toNat + j < 2^64 := by omega
      simp [address, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt fit, hj]
    · rw [← same, stackSize]
      have valid := entry.geometry.stackValid
      rw [stackSize] at valid
      change p.stack.toNat + 8 ≤ 2^64 at valid
      change p.stack.toNat ≤ (address p.stack i).toNat ∧
        (address p.stack i).toNat < p.stack.toNat + 8
      have small : i < 2^64 := by omega
      have fit : p.stack.toNat + i < 2^64 := by omega
      simp [address, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt fit, hi]
  have len : p.bytes.length = p.extent := sliceLength _ _ _
  simp only [reference, reference_correct p.bytes]
  by_cases hgood : guards p = true
  · have ⟨lower, upper, parity⟩ : 4 ≤ p.extent ∧ p.extent ≤ 65535 ∧ p.extent % 2 = 0 := by
      simpa only [guards, decide_eq_true_eq] using hgood
    have vlen : (v.regs.r8).toNat = p.extent := congrArg BitVec.toNat vCount
    let middle := validationRows p
    let u := along p.entry v middle
    let hi := UInt8.ofBitVec (s.mem.read (address p.span 0))
    let lo := UInt8.ofBitVec (s.mem.read (address p.span 1))
    let rest := slice s.mem.read (address p.span 2) (p.extent-2)
    have bytes : p.bytes = hi :: lo :: rest := by
      have hge : p.extent - 2 + 2 = p.extent := by omega
      change slice s.mem.read p.span p.extent = _
      rw [← hge, sliceFirst]
      simp [hi, lo, rest, address, hge]
    have vl := checkValidation p v (by simpa [hgood] using vp)
      vIn vOut vRet vZero vlen lower
    change plan p.entry middle v u ∧ u.mem = v.mem ∧ u.regs.rdx = p.output ∧
      u.regs.rax = 0 ∧ u.regs.rsp = p.stack ∧ _ at vl
    obtain ⟨mPlan, um, uOut, uZero, uRet, route⟩ := vl
    rw [vm] at um route
    change (if uint16 hi lo = p.extent - 2 then ScanStart p u 0 (p.extent-2)
      else u.rip = address p.entry 84) at route
    by_cases sameLength : uint16 hi lo = p.extent - 2
    · rw [if_pos sameLength] at route
      obtain ⟨rows, t, run, idx, events, pc, status, stack, mem⟩ :=
        scan p u 0 (p.extent-2) route (by omega) (by omega) (by omega) (by omega)
        (by rw [um]; exact ret) separate
      have sliceEq : slice u.mem.read (address p.span (0+2)) (p.extent-2) = rest := by
        simp [um, rest]
      rw [sliceEq] at events mem
      refine ⟨head ++ (middle ++ rows), t, appendPlan hPlan (appendPlan mPlan run),
        (entryIndices p).append ((validationIndices p).append idx), ?_, pc, status, stack, ?_⟩
      · simp [head, middle, traceSplit, hgood, bytes, rest, sameLength, events]
      · have bound : p.extent - 2 + 2 ≤ 65535 := by omega
        have min : 2 ≤ p.extent - 2 := by omega
        have even : (p.extent - 2) % 2 = 0 := by omega
        have bound' : p.extent - 2 ≤ 65533 := by omega
        simpa [um, bytes, wireOffers, rest, bound, bound', min, even, sameLength] using mem
    · rw [if_neg sameLength] at route
      obtain ⟨run, pc, status, stack, mem⟩ := finish p u route uOut uRet (by rw [um]; exact ret) separate
      refine ⟨head ++ (middle ++ storeRows p), _, appendPlan hPlan (appendPlan mPlan run),
        (entryIndices p).append ((validationIndices p).append (storeIndices p)), ?_, pc, status, stack, ?_⟩
      · simp [head, middle, traceSplit, hgood, bytes, rest, sameLength, storeEvents]
      · have zero : u.regs.rax = 0 := uZero
        simpa [um, bytes, wireOffers, rest, sameLength, zero] using mem
  · rw [if_neg hgood] at vp
    obtain ⟨run, pc, status, stack, mem⟩ := finish p v vp vOut vRet (by rw [vm]; exact ret) separate
    refine ⟨head ++ storeRows p, _, appendPlan hPlan run,
      (entryIndices p).append (storeIndices p), ?_, pc, status, stack, ?_⟩
    · simp [head, traceSplit, hgood, storeEvents]
    · have zero : v.regs.rax = 0 := vZero
      simpa [vm, wireOnGuardsFalse p len hgood, zero] using mem

end Quic.SigalgsOk.X86_64
