import Expected.QuicRangeRemoveARM64Trace
import Proofs.QuicRangeRemoveARM64Entry
import Proofs.QuicRangeRemoveARM64Exit
import Proofs.QuicRangeRemoveReference

namespace Quic.RangeRemove.ARM64
open Arm64

private theorem perm_write8 (m : Memory) (a q : Word) (v : BitVec 8) :
    (m.write8 a v).perm q = m.perm q := by
  by_cases eq : q = a
  · subst q
    unfold Memory.perm Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simp [Memory.perm, Memory.write8, eq]

private theorem lazy_write8 (m : Memory) (a q : Word) (v : BitVec 8)
    (h : m.isLazyFree q = false) : (m.write8 a v).isLazyFree q = false := by
  by_cases eq : q = a
  · subst q
    unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simpa [Memory.isLazyFree, Memory.write8, eq] using h

private theorem allPerm_write8 (m : Memory) (p : Option Perm → Bool) (a q : Word)
    (v : BitVec 8) (n : Nat) : (m.write8 a v).allPerm p q n = m.allPerm p q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm_write8, ih]

private theorem nonLazy_write8 (m : Memory) (a q : Word) (v : BitVec 8) (n : Nat)
    (h : m.allNoLazyFree q n = true) : (m.write8 a v).allNoLazyFree q n = true := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
      simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at ⊢ h
      exact ⟨lazy_write8 m a q v h.1, ih _ h.2⟩

private theorem writable_write64 (m : Memory) (a q v : Word) (n : Nat) :
    (m.write64 a v).canWrite q n = m.canWrite q n := by
  simp [Memory.canWrite, Memory.write64, allPerm_write8]

private theorem readable_write8 (m : Memory) (a q : Word) (v : BitVec 8) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 a v).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true, allPerm_write8] at ⊢ h
  exact ⟨h.1, nonLazy_write8 _ _ _ _ _ h.2⟩

private theorem readable_write64 (m : Memory) (a q v : Word) (n : Nat)
    (h : m.canRead q n = true) : (m.write64 a v).canRead q n = true := by
  unfold Memory.write64
  repeat' apply readable_write8
  exact h

private theorem appendSteps {p : Program} {a b c : State} {n m : Nat}
    (h : CountedSteps p n a b) (later : CountedSteps p m b c) :
    CountedSteps p (m+n) a c := by
  induction h with
  | zero => exact later
  | next f _ ih => exact .next f (ih later)

private theorem source_eq {s : State} {space : Word} {cursor : Nat}
    (small : cursor < 12) (cursorReg : (w s 1).toNat = cursor)
    (baseReg : w s 3 = space + 80) :
    rangeSource s = rangeAddr space (cursor + 1) := by
  unfold rangeSource rangeAddr
  change w s 3 + ((w s 1 + 1) <<< (4 : Nat)) = _
  rw [baseReg]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, cursorReg]
  have h : cursor + 1 < 2^64 := by omega
  change ((cursor + 1) % 2^64) <<< 4 % 2^64 = _
  rw [Nat.mod_eq_of_lt h]
  simp [Nat.shiftLeft_eq, Nat.mul_comm]

private theorem slotStride (space : Word) (cursor : Nat) :
    rangeAddr space (cursor+1) = rangeAddr space cursor + 16 := by
  unfold rangeAddr
  rw [Nat.mul_succ, BitVec.ofNat_add]
  simp [BitVec.add_assoc]

private theorem word_sub16 (space : Word) (cursor : Nat) :
    rangeAddr space (cursor+1) - 16 = rangeAddr space cursor := by
  rw [slotStride]
  bv_omega

private theorem word_sub8 (space : Word) (cursor : Nat) :
    rangeAddr space (cursor+1) - 8 = rangeAddr space cursor + 8 := by
  rw [slotStride]
  bv_omega

private theorem cursor_inc {s : State} {cursor : Nat} (small : cursor < 12)
    (cur : (w s 1).toNat = cursor) : (w s 1 + 1).toNat = cursor + 1 := by
  rw [BitVec.toNat_add, cur]
  exact Nat.mod_eq_of_lt (by change cursor+1 < 2^64; omega)

private theorem permissions_after (b space : Word) (m : Memory) (cursor : Nat)
    (prior : EndpointPerm b space m) : EndpointPerm b space (copyRange m space cursor) := by
  intro j bound half whereHalf addr
  obtain ⟨r, w, a⟩ := prior j bound half whereHalf
  refine ⟨?_, ?_, a⟩
  · unfold copyRange
    exact readable_write64 _ _ _ _ _ (readable_write64 _ _ _ _ _ r)
  · simpa [copyRange, writable_write64] using w

private structure LoopHead (base space n : Word) (cursor : Nat) (s : State) : Prop where
  image : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base + 28
  spaceReg : w s 0 = space
  indexReg : (w s 1).toNat = cursor
  countReg : w s 2 = n
  baseReg : w s 3 = space + 80
  permissions : EndpointPerm base space s.mem
  countWrite : s.mem.canWrite (space + 72) 8 = true

private theorem copyStep {base space n : Word} {cursor : Nat} {s : State}
    (state : LoopHead base space n cursor s) (small : n.toNat ≤ 12)
    (before : cursor + 1 < n.toNat) :
    ∃ t, Traced base (iterationTrace base (rangeAddr space (cursor+1))) s t ∧ LoopHead base space n (cursor+1) t ∧
      t.mem = copyRange s.mem space cursor ∧ t.sp = s.sp ∧
      (∀ reg : BitVec 5, 8 ≤ reg.toNat → t.regs.read reg = s.regs.read reg) := by
  have bound : cursor < 12 := by omega
  have srcBound : cursor+1 < 12 := by omega
  have src := source_eq bound state.indexReg state.baseReg
  have dst := word_sub16 space cursor
  have dstHi := word_sub8 space cursor
  obtain ⟨srcRead, _, _⟩ := state.permissions (cursor+1) srcBound 0 (.inl rfl)
  obtain ⟨srcHiRead, _, _⟩ := state.permissions (cursor+1) srcBound 8 (.inr rfl)
  obtain ⟨_, dstWrite, dstApart⟩ := state.permissions cursor bound 0 (.inl rfl)
  obtain ⟨_, dstHiWrite, dstHiApart⟩ := state.permissions cursor bound 8 (.inr rfl)
  have more : (w s 1 + 1).toNat < (w s 2).toNat := by
    rw [state.countReg, cursor_inc bound state.indexReg]
    exact before
  have canShift : ShiftAvailable s := by
    simp only [ShiftAvailable, src, dst, dstHi, writable_write64]
    exact ⟨by simpa using srcRead, srcHiRead, by simpa using dstWrite, dstHiWrite⟩
  have apart : DisjointCode base s := by
    simp only [DisjointCode, src, dst, dstHi]
    intro i hi j hj
    exact ⟨by simpa using dstApart i hi j hj, dstHiApart i hi j hj⟩
  obtain ⟨t, steps, pc, live, mem, stack, incr, reg⟩ :=
    iteration_traced base s state.image state.running state.pc more canShift apart
  rw [src] at steps
  have memEq : t.mem = copyRange s.mem space cursor := by
    simp only [mem, shiftedRAM, copyRange, src, dst, dstHi]
  have image' : HasImage base t.mem := by
    rw [memEq]
    unfold copyRange
    apply preserveImage64 (pointer := rangeAddr space cursor + 8) _ dstHiApart
    apply preserveImage64 state.image
    simpa using dstApart
  have same0 : w t 0 = w s 0 := reg 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have same2 : w t 2 = w s 2 := reg 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have same3 : w t 3 = w s 3 := reg 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨t, steps, ⟨image', live, pc, ?_, ?_, ?_, ?_, ?_, ?_⟩, memEq, stack, ?_⟩
  · exact same0.trans state.spaceReg
  · change (t.readReg64 (.gpr 1)).toNat = _
    rw [incr]
    exact cursor_inc bound state.indexReg
  · exact same2.trans state.countReg
  · exact same3.trans state.baseReg
  · rw [memEq]
    exact permissions_after _ _ _ _ state.permissions
  · simpa [memEq, copyRange, writable_write64] using state.countWrite
  · intro r h
    apply reg <;> (intro bad; rw [bad] at h; contradiction)

private theorem allCopies {base space n : Word} (fuel cursor : Nat) (s : State)
    (state : LoopHead base space n cursor s) (small : n.toNat ≤ 12)
    (last : cursor + fuel < n.toNat) :
    ∃ t, Traced base (loopTrace base space cursor fuel) s t ∧
      LoopHead base space n (cursor + fuel) t ∧
      t.mem = copyRanges space cursor s.mem fuel ∧ t.sp = s.sp ∧
      (∀ reg : BitVec 5, 8 ≤ reg.toNat → t.regs.read reg = s.regs.read reg) := by
  induction fuel generalizing cursor s with
  | zero => exact ⟨s, .nil s, state, rfl, rfl, fun _ _ => rfl⟩
  | succ fuel ih =>
    obtain ⟨stepState, one, st, mem, stack, reg⟩ := copyStep state small (by omega)
    obtain ⟨t, steps, st', mem', stack', reg'⟩ := ih (cursor+1) stepState st (by omega)
    refine ⟨t, appendTrace one steps, ?_, ?_, stack'.trans stack, fun r h => (reg' r h).trans (reg r h)⟩
    · simpa only [show cursor + (fuel+1) = cursor+1+fuel by omega] using st'
    · rw [copyRanges, ← mem]
      exact mem'

private theorem protected_ne (reg : BitVec 5) (h : 8 ≤ reg.toNat)
    (clobbered : BitVec 5) (small : clobbered.toNat < 8) : reg ≠ clobbered := by
  intro eq
  rw [eq] at h
  omega

theorem call_traced : CallTraceExpected := by
  intro base s initial
  obtain ⟨head, entrySteps, entryMem, entrySP, entryRunning, entryRegs, okay, denied⟩ :=
    entry_traced base s initial.image initial.live initial.pc initial.countReadable initial.indexReadable
  let space := w s 0
  let i := (index s).toNat
  let n := count s
  have ambient (r : BitVec 5) (h : 8 ≤ r.toNat) : head.regs.read r = s.regs.read r :=
    entryRegs r (protected_ne _ h 0 (by decide)) (protected_ne _ h 1 (by decide))
      (protected_ne _ h 2 (by decide)) (protected_ne _ h 3 (by decide))
  by_cases accepted : accepted s
  · obtain ⟨pc, spaceReg, indexReg, countReg, baseReg⟩ := okay accepted
    have small : n.toNat ≤ 12 := accepted.1
    have publicIndex : i < n.toNat := accepted.2
    have loopState : LoopHead base space n i head := by
      refine ⟨?_, entryRunning, pc, spaceReg, congrArg BitVec.toNat indexReg, countReg, baseReg, ?_, ?_⟩
      · rw [entryMem]; exact initial.image
      · rw [entryMem]; exact initial.endpoints
      · rw [entryMem]; exact initial.countWritable
    let fuel := n.toNat - 1 - i
    have last : i + fuel < n.toNat := by dsimp [fuel]; omega
    have sourceLast : i + fuel < 12 := by omega
    obtain ⟨done, loopSteps, loopState', loopMem, loopSP, loopRegs⟩ :=
      allCopies fuel i head loopState small last
    have exitTaken : (w done 2).toNat ≤ (w done 1 + 1).toNat := by
      rw [loopState'.countReg, cursor_inc sourceLast loopState'.indexReg]
      dsimp [fuel]
      omega
    have exitPermit : done.mem.canWrite (w done 0 + 72) 8 = true := by
      rw [loopState'.spaceReg]
      exact loopState'.countWrite
    have exitApart : Apart base (w done 0 + 72) := by
      rw [loopState'.spaceReg]
      exact initial.countApart
    obtain ⟨result, epilogue, status, ret, live, stack, mem, regs⟩ :=
      exit_traced base done loopState'.image loopState'.running loopState'.pc exitTaken exitPermit exitApart
    have full : Traced base (callTrace base s) s result := by
      simp only [callTrace, if_pos (show (count s).toNat ≤ 12 ∧ (index s).toNat < (count s).toNat from accepted), List.append_assoc]
      change Traced base (exitTrace base (w done 0)) done result at epilogue
      rw [loopState'.spaceReg] at epilogue
      exact appendTrace entrySteps (appendTrace loopSteps epilogue)
    refine ⟨result, full, ?_, stack.trans (loopSP.trans entrySP), live, ?_, ?_, ?_⟩
    · have returnReg := (loopRegs 30 (by decide)).trans (ambient 30 (by decide))
      exact ret.trans returnReg
    · rw [status]
      have permitted : (count s).toNat ≤ capacity ∧ (index s).toNat < (count s).toNat := accepted
      simp [Quic.RangeRemove.status, permitted]
    · change _ = if n.toNat ≤ 12 ∧ i < n.toNat then
        (copyRanges space i s.mem fuel).write64 (space + 72) (n - 1) else s.mem
      change result.mem = done.mem.write64 (w done 0 + 72) (w done 2 - 1) at mem
      rw [if_pos ⟨small, publicIndex⟩, mem, loopState'.spaceReg, loopState'.countReg, loopMem, entryMem]
    · intro r h
      exact (regs r (protected_ne _ h 0 (by decide)) (protected_ne _ h 2 (by decide))
        (protected_ne _ h 4 (by decide))).trans ((loopRegs r h).trans (ambient r h))
  · obtain ⟨pc, err⟩ := denied accepted
    have run : Traced base (callTrace base s) s head := by
      simp only [callTrace, if_neg (show ¬ ((count s).toNat ≤ 12 ∧ (index s).toNat < (count s).toNat) from accepted)]
      exact entrySteps
    refine ⟨head, run, pc, entrySP, entryRunning, ?_, ?_, ambient⟩
    · rw [err]
      have impossible : ¬ ((count s).toNat ≤ capacity ∧ (index s).toNat < (count s).toNat) := accepted
      simp [Quic.RangeRemove.status, impossible]
    · exact entryMem.trans (if_neg accepted).symm

private theorem loopTrace_length (base space : Word) (cursor fuel : Nat) :
    (loopTrace base space cursor fuel).length = 10 * fuel := by
  induction fuel generalizing cursor with
  | zero => rfl
  | succ fuel ih =>
    change (iterationTrace base _ ++ loopTrace base space (cursor+1) fuel).length = _
    rw [List.length_append, ih]
    change 10 + 10 * fuel = _
    omega

private theorem trace_length (base : Word) (s : State) :
    (callTrace base s).length = callSteps s ∧ callSteps s ≤ 124 := by
  unfold callTrace callSteps entryTrace
  by_cases big : 12 < (count s).toNat
  · have denied : ¬ ((count s).toNat ≤ 12 ∧ (index s).toNat < (count s).toNat) := by omega
    simp [big, denied, preloadTrace, rejectTrace]
  · by_cases past : (count s).toNat ≤ (index s).toNat
    · have denied : ¬ ((count s).toNat ≤ 12 ∧ (index s).toNat < (count s).toNat) := by omega
      simp [big, past, denied, preloadTrace, rejectTrace]
    · have allowed : (count s).toNat ≤ 12 ∧ (index s).toNat < (count s).toNat := by omega
      simp [big, past, allowed, preloadTrace, loopTrace_length, exitTrace]
      omega

theorem call : CallExpected := by
  intro base s initial
  obtain ⟨t, trace, rest⟩ := call_traced base s initial
  obtain ⟨length, bound⟩ := trace_length base s
  exact ⟨t, length ▸ traced_steps trace, bound, rest⟩

theorem observed_trace : ObservedTraceExpected := by
  intro base s t si ti space indexPtr counts indices lr
  obtain ⟨u, runS, returnS, _⟩ := call_traced base s si
  obtain ⟨v, runT, returnT, _⟩ := call_traced base t ti
  have same : callTrace base s = callTrace base t := by
    simp only [callTrace, entryTrace, preloadTrace, space, indexPtr, counts, indices]
  exact ⟨callTrace base s, u, v, runS, same.symm ▸ runT, returnS.trans (lr.trans returnT.symm)⟩

end Quic.RangeRemove.ARM64
