import Expected.QuicRangeInsertRISCV64Call
import Proofs.QuicRangeInsertRISCV64Exit

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

theorem patchWord_mem_eq (s t : RAMMachine) (physical value : Address) (h : s.mem = t.mem) :
    (patchWord s physical value).mem = (patchWord t physical value).mem := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, h]

private theorem copyState_mem_eq (c : RunContext) (s t : RAMMachine) (i : Nat) (h : s.mem = t.mem) :
    (copyState c s i).mem = (copyState c t i).mem := by
  simp only [copyState, wordAt_mem_eq c s t _ h]
  exact patchWord_mem_eq _ _ _ _ (patchWord_mem_eq _ _ _ _ h)

theorem copyLoop_succ (c : RunContext) (s : RAMMachine) (cursor fuel : Nat) :
    copyLoop c s cursor fuel.succ = copyLoop c (copyState c s cursor) (cursor - 1) fuel := by
  unfold copyLoop
  rfl

set_option maxHeartbeats 1500000 in
private theorem copyLoop_mem_eq (c : RunContext) (s t : RAMMachine) (cursor fuel : Nat) (h : s.mem = t.mem) :
    (copyLoop c s cursor fuel).mem = (copyLoop c t cursor fuel).mem := by
  induction fuel generalizing cursor s t with
  | zero => exact h
  | succ fuel ih =>
    rw [copyLoop_succ, copyLoop_succ]
    exact ih (copyState c s cursor) (copyState c t cursor) (cursor - 1) (copyState_mem_eq c s t cursor h)

private theorem exitRAM_mem_eq (c : RunContext) (s t : RAMMachine) (i : Nat) (pn n : Address)
    (h : s.mem = t.mem) : (exitRAM c s i pn n).mem = (exitRAM c t i pn n).mem :=
  patchWord_mem_eq _ _ _ _ (patchWord_mem_eq _ _ _ _ (patchWord_mem_eq _ _ _ _ h))

set_option maxHeartbeats 2000000 in
private theorem copies (c : RunContext) (p : ScalarInputs) (s : RAMMachine) (cursor fuel : Nat)
    (plat : Platform c) (head : LoopHead c p s cursor) (cap : cursor < 12)
    (enough : p.index.toNat + fuel ≤ cursor) :
    ∃ t q, Traced c (loopTrace c cursor fuel) s t ∧ LoopHead c q t (cursor - fuel) ∧
      q.link = p.link ∧ q.index = p.index ∧ q.count = p.count ∧
      t.regs.get? .x12 = s.regs.get? .x12 ∧ t.mem = (copyLoop c s cursor fuel).mem := by
  induction fuel generalizing cursor p s with
  | zero => exact ⟨s, p, .nil s, head, rfl, rfl, rfl, rfl, rfl⟩
  | succ prior ih =>
    obtain ⟨u, r, first, next, link, idx, count, pn, mem⟩ :=
      iteration c s p cursor plat head cap (by omega)
    obtain ⟨t, q, tail, finish, l, i, n, pn', mem'⟩ :=
      ih r u (cursor - 1) next (by omega) (by rw [idx]; omega)
    refine ⟨t, q, trace_append first tail, ?_, l.trans link, i.trans idx, n.trans count,
      pn'.trans pn, ?_⟩
    · simpa only [show cursor - (prior+1) = cursor - 1 - prior by omega] using finish
    · rw [copyLoop_succ]
      exact mem'.trans (copyLoop_mem_eq c u (copyState c s cursor) (cursor - 1) prior mem)

private theorem entryLength (c : RunContext) : (entryTrace c).length ≤ 12 := by
  unfold entryTrace
  by_cases a : 12 < (count c).toNat
  · simp [a, rejectTrace]
  · by_cases b : (count c).toNat < (index c).toNat
    · simp [a, b, rejectTrace]
    · by_cases d : (index c).toNat = 12
      · have no : ¬ (count c).toNat < 12 := by omega
        simp [a, d, no, discardTrace]
      · by_cases f : (count c).toNat = 12
        · have no : ¬ 12 < (index c).toNat := by omega
          simp [d, f, no]
        · simp [a, b, d, f]

private theorem loopLength (c : RunContext) (cursor fuel : Nat) :
    (loopTrace c cursor fuel).length = 9*fuel := by
  induction fuel generalizing cursor with
  | zero => rfl
  | succ fuel ih =>
    simp [loopTrace, iterationTrace, ih]
    omega

theorem call : CallExpected := by
  intro c p en
  have e := entry c p en
  let n := (count c).toNat
  let i := (index c).toNat
  let k := cursorStart c
  by_cases active : n ≤ 12 ∧ i ≤ n ∧ i < 12
  · rw [if_pos active] at e
    obtain ⟨s, head, first, ready, link, idx, count, pn, mem⟩ := e
    have cap : k < 12 := by unfold k cursorStart; omega
    have fits : i ≤ k := by unfold k cursorStart; omega
    obtain ⟨u, mid, tail, done, link', idx', count', pn', mem'⟩ :=
      copies c head s k (k - i) en.platform ready cap (by rw [idx]; change i+(k - i) ≤ k; omega)
    have eq : k - (k - i) = mid.index.toNat := by rw [idx',idx]; change k - (k - i) = i; omega
    rw [eq] at done
    have iEq : mid.index.toNat = i := by rw [idx', idx]
    have small : mid.index.toNat < 12 := iEq ▸ active.2.2
    obtain ⟨t, final, returned, ram⟩ := exit c u mid en.platform done small (pn'.trans pn)
    have traceEq : callTrace c = entryTrace c ++ loopTrace c k (k - i) ++ exitTrace c i := if_pos active
    rw [iEq] at final ram
    refine ⟨t, traceEq ▸ trace_append (trace_append first tail) final, ?_, ?_, ?_⟩
    · rw [traceEq, List.length_append, List.length_append, loopLength]
      have a := entryLength c
      have b : (exitTrace c i).length = 9 := rfl
      omega
    · rw [link',link] at returned
      have valid : Quic.RangeInsert.valid n i := ⟨active.1,active.2.1⟩
      change Returned c t p.link ((Quic.RangeInsert.status n i).toBitVec)
      simpa only [Quic.RangeInsert.status, if_pos valid] using returned
    · unfold callRAM
      rw [if_pos active, ram, count', count]
      exact exitRAM_mem_eq _ _ _ _ _ _ (mem'.trans (copyLoop_mem_eq c s c.initial k (k - i) mem))
  · rw [if_neg active] at e
    obtain ⟨t, trace, returned, mem⟩ := e
    have traceEq : callTrace c = entryTrace c := if_neg active
    refine ⟨t, traceEq ▸ trace, ?_, returned, ?_⟩
    · rw [traceEq]
      exact Nat.le_trans (entryLength c) (by decide)
    · exact mem.trans (congrArg (fun m : RAMMachine => m.mem) (if_neg active)).symm

end Quic.RangeInsert.RISCV64
