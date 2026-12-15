import Expected.QuicRangesRemoveARM64Trace
import Proofs.QuicRangesRemoveARM64Entry
import Proofs.QuicRangesRemoveARM64Exit
import Proofs.QuicRangesRemoveReference

namespace Quic.RangesRemove.ARM64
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
    (small : cursor < 12) (cursorReg : (w s 2).toNat = cursor)
    (baseReg : w s 5 = space + 8) :
    rangeSource s = rangeAddr space (cursor + 1) := by
  unfold rangeSource rangeAddr
  change w s 5 + ((w s 2 + 1) <<< (4 : Nat)) = _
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
    (cur : (w s 2).toNat = cursor) : (w s 2 + 1).toNat = cursor + 1 := by
  rw [BitVec.toNat_add, cur]
  exact Nat.mod_eq_of_lt (by change cursor+1 < 2^64; omega)

private theorem permissions_after (b space : Word) (m : Memory) (cap cursor : Nat)
    (prior : EndpointPerm b space cap m) : EndpointPerm b space cap (copyRange m space cursor) := by
  intro j bound half whereHalf addr
  obtain ⟨r, w, a⟩ := prior j bound half whereHalf
  refine ⟨?_, ?_, a⟩
  · unfold copyRange
    exact readable_write64 _ _ _ _ _ (readable_write64 _ _ _ _ _ r)
  · simpa [copyRange, writable_write64] using w

private structure LoopHead (base space n : Word) (cap cursor : Nat) (s : State) : Prop where
  image : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base + 28
  spaceReg : w s 0 = space
  indexReg : (w s 2).toNat = cursor
  countReg : w s 4 = n
  baseReg : w s 5 = space + 8
  permissions : EndpointPerm base space cap s.mem
  countWrite : s.mem.canWrite space 1 = true

private theorem copyStep {base space n : Word} {cap cursor : Nat} {s : State}
    (state : LoopHead base space n cap cursor s) (small : n.toNat ≤ 12) (enough : n.toNat ≤ cap)
    (before : cursor + 1 < n.toNat) :
    ∃ t, stableState t = stableState s ∧ Traced base (iterationTrace base (rangeAddr space (cursor+1))) s t ∧ LoopHead base space n cap (cursor+1) t ∧
      t.mem = copyRange s.mem space cursor ∧ t.sp = s.sp ∧
      (∀ reg : BitVec 5, 9 ≤ reg.toNat → t.regs.read reg = s.regs.read reg) := by
  have bound : cursor < 12 := by omega
  have src := source_eq bound state.indexReg state.baseReg
  have dst := word_sub16 space cursor
  have dstHi := word_sub8 space cursor
  obtain ⟨srcRead, _, _⟩ := state.permissions (cursor+1) (by omega) 0 (.inl rfl)
  obtain ⟨srcHiRead, _, _⟩ := state.permissions (cursor+1) (by omega) 8 (.inr rfl)
  obtain ⟨_, dstWrite, dstApart⟩ := state.permissions cursor (by omega) 0 (.inl rfl)
  obtain ⟨_, dstHiWrite, dstHiApart⟩ := state.permissions cursor (by omega) 8 (.inr rfl)
  have more : (w s 2 + 1).toNat < (w s 4).toNat := by
    rw [state.countReg, cursor_inc bound state.indexReg]
    exact before
  have canShift : ShiftAvailable s := by
    simp only [ShiftAvailable, src, dst, dstHi]
    exact ⟨by simpa using srcRead, srcHiRead, by simpa using dstWrite, dstHiWrite⟩
  have apart : DisjointCode base s := by
    simp only [DisjointCode, src, dst, dstHi]
    intro i hi j hj
    exact ⟨by simpa using dstApart i hi j hj, dstHiApart i hi j hj⟩
  obtain ⟨t, stable, steps, pc, live, mem, stack, incr, reg⟩ :=
    iteration_framed base s state.image state.running state.pc more canShift apart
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
  have same2 : w t 4 = w s 4 := reg 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have same3 : w t 5 = w s 5 := reg 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨t, stable, steps, ⟨image', live, pc, ?_, ?_, ?_, ?_, ?_, ?_⟩, memEq, stack, ?_⟩
  · exact same0.trans state.spaceReg
  · change (t.readReg64 (.gpr 2)).toNat = _
    rw [incr]
    exact cursor_inc bound state.indexReg
  · exact same2.trans state.countReg
  · exact same3.trans state.baseReg
  · rw [memEq]
    exact permissions_after _ _ _ _ _ state.permissions
  · simpa [memEq, copyRange, writable_write64] using state.countWrite
  · intro r h
    apply reg <;> (intro bad; rw [bad] at h; contradiction)

private theorem allCopies {base space n : Word} {cap : Nat} (fuel cursor : Nat) (s : State)
    (state : LoopHead base space n cap cursor s) (small : n.toNat ≤ 12) (enough : n.toNat ≤ cap)
    (last : cursor + fuel < n.toNat) :
    ∃ t, stableState t = stableState s ∧ Traced base (loopTrace base space cursor fuel) s t ∧
      LoopHead base space n cap (cursor + fuel) t ∧
      t.mem = copyRanges space cursor s.mem fuel ∧ t.sp = s.sp ∧
      (∀ reg : BitVec 5, 9 ≤ reg.toNat → t.regs.read reg = s.regs.read reg) := by
  induction fuel generalizing cursor s with
  | zero => exact ⟨s, rfl, .nil s, state, rfl, rfl, fun _ _ => rfl⟩
  | succ fuel ih =>
    obtain ⟨stepState, stable, one, st, mem, stack, reg⟩ := copyStep state small enough (by omega)
    obtain ⟨t, preservedState, steps, st', mem', stack', reg'⟩ := ih (cursor+1) stepState st (by omega)
    refine ⟨t, preservedState.trans stable, appendTrace one steps, ?_, ?_, stack'.trans stack, fun r h => (reg' r h).trans (reg r h)⟩
    · simpa only [show cursor + (fuel+1) = cursor+1+fuel by omega] using st'
    · rw [copyRanges, ← mem]
      exact mem'

private theorem protected_ne (reg : BitVec 5) (h : 9 ≤ reg.toNat)
    (clobbered : BitVec 5) (small : clobbered.toNat < 9) : reg ≠ clobbered := by
  intro eq
  rw [eq] at h
  omega

theorem call_framed :
  ∀ base s, CallEntry base s →
    ∃ t, stableState t = stableState s ∧ Traced base (callTrace base s) s t ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 (.gpr 0) = (Quic.RangesRemove.status (count s).toNat (index s).toNat (capacity s).toNat).toBitVec ∧
      t.mem = callMemory s ∧
      (∀ reg : BitVec 5, 9 ≤ reg.toNat → t.regs.read reg = s.regs.read reg) := by
  intro base s initial
  obtain ⟨head, initStable, entrySteps, entryMem, entrySP, entryRunning, entryRegs, okay, denied⟩ :=
    entry_framed base s initial.image initial.live initial.pc initial.countReadable initial.indexReadable initial.capacityReadable
  let space := w s 0
  let i := (index s).toNat
  let n := count s
  have ambient (r : BitVec 5) (h : 9 ≤ r.toNat) : head.regs.read r = s.regs.read r :=
    entryRegs r (protected_ne _ h 0 (by decide)) (protected_ne _ h 3 (by decide))
      (protected_ne _ h 2 (by decide)) (protected_ne _ h 4 (by decide)) (protected_ne _ h 5 (by decide))
  by_cases accepted : accepted s
  · obtain ⟨pc, spaceReg, indexReg, countReg, baseReg⟩ := okay accepted
    have supported := initial.capacitySupported
    unfold supportedCapacity at supported
    have small : n.toNat ≤ 12 := by
      have h : n.toNat ≤ (capacity s).toNat := accepted.1
      omega
    have publicIndex : i < n.toNat := accepted.2
    have loopState : LoopHead base space n (capacity s).toNat i head := by
      refine ⟨?_, entryRunning, pc, spaceReg, congrArg BitVec.toNat indexReg, countReg, baseReg, ?_, ?_⟩
      · rw [entryMem]; exact initial.image
      · rw [entryMem]; exact initial.endpoints
      · rw [entryMem]; exact initial.countWritable
    let fuel := n.toNat - 1 - i
    have last : i + fuel < n.toNat := by dsimp [fuel]; omega
    have sourceLast : i + fuel < 12 := by omega
    obtain ⟨done, loopStable, loopSteps, loopState', loopMem, loopSP, loopRegs⟩ :=
      allCopies fuel i head loopState small accepted.1 last
    have exitTaken : (w done 4).toNat ≤ (w done 2 + 1).toNat := by
      rw [loopState'.countReg, cursor_inc sourceLast loopState'.indexReg]
      dsimp [fuel]
      omega
    have exitPermit : done.mem.canWrite (w done 0) 1 = true := by
      rw [loopState'.spaceReg]
      exact loopState'.countWrite
    have exitApart : ∀ j, j < 84 → w done 0 ≠ base + BitVec.ofNat 64 j := by
      rw [loopState'.spaceReg]
      exact initial.countApart
    obtain ⟨result, exitStable, epilogue, status, ret, live, stack, mem, regs⟩ :=
      exit_framed base done loopState'.image loopState'.running loopState'.pc exitTaken exitPermit exitApart
    have full : Traced base (callTrace base s) s result := by
      simp only [callTrace, if_pos (show (count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat from accepted), List.append_assoc]
      change Traced base (exitTrace base (w done 0)) done result at epilogue
      rw [loopState'.spaceReg] at epilogue
      exact appendTrace entrySteps (appendTrace loopSteps epilogue)
    refine ⟨result, exitStable.trans (loopStable.trans initStable), full, ?_, stack.trans (loopSP.trans entrySP), live, ?_, ?_, ?_⟩
    · have returnReg := (loopRegs 30 (by decide)).trans (ambient 30 (by decide))
      exact ret.trans returnReg
    · rw [status]
      have permitted : (count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat := accepted
      simp [Quic.RangesRemove.status, permitted]
    · change _ = if n.toNat ≤ (capacity s).toNat ∧ i < n.toNat then
        (copyRanges space i s.mem fuel).write8 space ((n - 1).setWidth 8) else s.mem
      change result.mem = done.mem.write8 (w done 0) ((w done 4 - 1).setWidth 8) at mem
      rw [if_pos ⟨accepted.1, publicIndex⟩, mem, loopState'.spaceReg, loopState'.countReg, loopMem, entryMem]
    · intro r h
      exact (regs r (protected_ne _ h 0 (by decide)) (protected_ne _ h 4 (by decide))
        (protected_ne _ h 6 (by decide))).trans ((loopRegs r h).trans (ambient r h))
  · obtain ⟨pc, err⟩ := denied accepted
    have run : Traced base (callTrace base s) s head := by
      simp only [callTrace, if_neg (show ¬ ((count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat) from accepted)]
      exact entrySteps
    refine ⟨head, initStable, run, pc, entrySP, entryRunning, ?_, ?_, ambient⟩
    · rw [err]
      have impossible : ¬ ((count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat) := accepted
      simp [Quic.RangesRemove.status, impossible]
    · exact entryMem.trans (if_neg accepted).symm

theorem call_traced : CallTraceExpected := by
  intro base s initial
  obtain ⟨t, _, rest⟩ := call_framed base s initial
  exact ⟨t, rest⟩

private theorem loopTrace_length (base space : Word) (cursor fuel : Nat) :
    (loopTrace base space cursor fuel).length = 8 * fuel := by
  induction fuel generalizing cursor with
  | zero => rfl
  | succ fuel ih =>
    change (iterationTrace base _ ++ loopTrace base space (cursor+1) fuel).length = _
    rw [List.length_append, ih]
    change 8 + 8 * fuel = _
    omega

theorem trace_length (base : Word) (s : State) (supported : supportedCapacity (capacity s).toNat) :
    (callTrace base s).length = callSteps s ∧ callSteps s ≤ 54 := by
  unfold supportedCapacity at supported
  unfold callTrace callSteps entryTrace
  by_cases big : (capacity s).toNat < (count s).toNat
  · have denied : ¬ ((count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat) := by omega
    simp [big, denied, preloadTrace, rejectTrace]
  · by_cases past : (count s).toNat ≤ (index s).toNat
    · have denied : ¬ ((count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat) := by omega
      simp [big, past, denied, preloadTrace, rejectTrace]
    · have allowed : (count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat := by omega
      simp [big, past, allowed, preloadTrace, loopTrace_length, exitTrace]
      omega

theorem call : CallExpected := by
  intro base s initial
  obtain ⟨t, trace, rest⟩ := call_traced base s initial
  obtain ⟨length, bound⟩ := trace_length base s initial.capacitySupported
  exact ⟨t, length ▸ traced_steps trace, bound, rest⟩

theorem observed_trace : ObservedTraceExpected := by
  intro base s t si ti space indexPtr counts indices caps lr
  obtain ⟨u, runS, returnS, _⟩ := call_traced base s si
  obtain ⟨v, runT, returnT, _⟩ := call_traced base t ti
  have same : callTrace base s = callTrace base t := by
    simp only [callTrace, entryTrace, preloadTrace, space, indexPtr, counts, indices, caps]
  exact ⟨callTrace base s, u, v, runS, same.symm ▸ runT, returnS.trans (lr.trans returnT.symm)⟩

end Quic.RangesRemove.ARM64
