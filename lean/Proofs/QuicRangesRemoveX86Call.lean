import Expected.QuicRangesRemoveX86Trace
import Proofs.QuicRangesRemoveX86Entry

namespace Quic.RangesRemove.X86_64
open X86

private theorem source_eq {s : Cpu} {space : Val} {cursor : Nat}
    (small : cursor < 12) (cursorReg : (s.regs.rdx).toNat = cursor)
    (baseReg : s.regs.r9 = space + 8) :
    rangeSource s = rangeAddr space (cursor + 1) := by
  unfold rangeSource rangeAddr
  change s.regs.r9 + ((s.regs.rdx + 1) <<< (4 : Nat)) = _
  rw [baseReg]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, cursorReg]
  have h : cursor + 1 < 2^64 := by omega
  change ((cursor + 1) % 2^64) <<< 4 % 2^64 = _
  rw [Nat.mod_eq_of_lt h]
  simp [Nat.shiftLeft_eq, Nat.mul_comm]

private theorem slotStride (space : Val) (cursor : Nat) :
    rangeAddr space (cursor+1) = rangeAddr space cursor + 16 := by
  unfold rangeAddr
  rw [Nat.mul_succ, BitVec.ofNat_add]
  simp [BitVec.add_assoc]

private theorem word_sub16 (space : Val) (cursor : Nat) :
    rangeAddr space (cursor+1) - 16 = rangeAddr space cursor := by
  rw [slotStride]
  bv_omega

private theorem word_sub8 (space : Val) (cursor : Nat) :
    rangeAddr space (cursor+1) - 8 = rangeAddr space cursor + 8 := by
  rw [slotStride]
  bv_omega

private theorem cursor_inc {s : Cpu} {cursor : Nat} (small : cursor < 12)
    (cur : (s.regs.rdx).toNat = cursor) : (s.regs.rdx + 1).toNat = cursor + 1 := by
  rw [BitVec.toNat_add, cur]
  exact Nat.mod_eq_of_lt (by change cursor+1 < 2^64; omega)

private theorem preserved_ne {r bad : GPR} (h : preserved r) (n : ¬ preserved bad) : r ≠ bad := by
  intro e
  exact n (e ▸ h)

private structure LoopHead (base : Val) (initial : Cpu) (cursor : Nat) (s : Cpu) : Prop where
  image : HasImage base s.mem
  live : s.ms = none
  pc : s.rip = addr base 21
  indexReg : s.regs.rdx.toNat = cursor
  countReg : s.regs.rcx = count initial
  baseReg : s.regs.r9 = initial.regs.rdi + 8
  spaceReg : s.regs.rdi = initial.regs.rdi
  stack : s.regs.rsp = initial.regs.rsp
  returnWord : returnAddress s = returnAddress initial

private theorem copyStep {base : Val} {initial s : Cpu} {cursor : Nat}
    (state : LoopHead base initial cursor s) (premises : CallEntry base initial)
    (small : (count initial).toNat ≤ 12) (enough : (count initial).toNat ≤ (capacity initial).toNat)
    (before : cursor + 1 < (count initial).toNat) :
    ∃ t, stableState t = stableState s ∧ Traced base (iterationTrace base (rangeAddr initial.regs.rdi (cursor+1))) s t ∧ LoopHead base initial (cursor+1) t ∧
      t.mem = copyRange s.mem initial.regs.rdi cursor ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  let space := initial.regs.rdi
  have bound : cursor < 12 := by omega
  have src := source_eq bound state.indexReg state.baseReg
  have dst := word_sub16 space cursor
  have dstHi := word_sub8 space cursor
  obtain ⟨loCode, loStack⟩ := premises.endpoints cursor (by omega) 0 (.inl rfl)
  obtain ⟨hiCode, hiStack⟩ := premises.endpoints cursor (by omega) 8 (.inr rfl)
  have more : (s.regs.rdx+1).toNat < s.regs.rcx.toNat := by
    rw [state.countReg, cursor_inc bound state.indexReg]
    exact before
  have lowApart : Apart base (rangeSource s-16) := by
    rw [src, dst]
    simpa using loCode
  have highApart : Apart base (rangeSource s-8) := by
    rw [src, dstHi]
    exact hiCode
  obtain ⟨t, stable, steps, pc, live, mem, incr, regs⟩ :=
    iteration_framed base s state.image state.live state.pc premises.loopCanonical more lowApart highApart
  rw [src] at steps
  have image' : HasImage base t.mem := by
    rw [mem]
    simp only [shiftRAM]
    apply keepImage base _ _ _ _ highApart
    exact keepImage base _ _ _ state.image lowApart
  have same (r : GPR) (a : r ≠ .rax) (b : r ≠ .r10) (c : r ≠ .r11) (d : r ≠ .rdx) :
      t.regs.get r = s.regs.get r := regs r a b c d
  have stackSame : t.regs.rsp = s.regs.rsp := same .rsp (by decide) (by decide) (by decide) (by decide)
  have memEq : t.mem = copyRange s.mem space cursor := by
    simp only [mem, shiftRAM, copyRange, src]
    change _ = (_ : Mem)
    dsimp only [space] at dst dstHi
    rw [dst, dstHi]
  refine ⟨t, stable, steps, ⟨image', live, pc, ?_, ?_, ?_, ?_, stackSame.trans state.stack, ?_⟩, memEq, ?_⟩
  · rw [incr]
    exact cursor_inc bound state.indexReg
  · exact (same .rcx (by decide) (by decide) (by decide) (by decide)).trans state.countReg
  · exact (same .r9 (by decide) (by decide) (by decide) (by decide)).trans state.baseReg
  · exact (same .rdi (by decide) (by decide) (by decide) (by decide)).trans state.spaceReg
  · rw [← state.returnWord]
    unfold returnAddress
    rw [stackSame, memEq]
    unfold copyRange Mem.readSize Mem.writeSize
    apply Mem.readN_congr
    intro i hi
    rw [writeN_other, writeN_other]
    · intro j hj
      simpa [state.stack] using loStack i hi j hj
    · intro j hj
      simpa [state.stack] using hiStack i hi j hj
  · intro r h
    apply regs <;> exact preserved_ne h (by simp [preserved])

private theorem allCopies {base : Val} {initial : Cpu} (fuel cursor : Nat) (s : Cpu)
    (state : LoopHead base initial cursor s) (premises : CallEntry base initial)
    (bound : (count initial).toNat ≤ 12) (enough : (count initial).toNat ≤ (capacity initial).toNat)
    (last : cursor + fuel < (count initial).toNat) :
    ∃ t, stableState t = stableState s ∧ Traced base (loopTrace base initial.regs.rdi cursor fuel) s t ∧
      LoopHead base initial (cursor + fuel) t ∧
      t.mem = copyRanges initial.regs.rdi cursor s.mem fuel ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  induction fuel generalizing cursor s with
  | zero => exact ⟨s, rfl, .nil s, state, rfl, fun _ _ => rfl⟩
  | succ fuel ih =>
    obtain ⟨stepState, stable, one, st, mem, reg⟩ := copyStep state premises bound enough (by omega)
    obtain ⟨t, preservedState, steps, st', mem', reg'⟩ := ih (cursor+1) stepState st (by omega)
    refine ⟨t, preservedState.trans stable, appendTrace one steps, ?_, ?_, fun r h => (reg' r h).trans (reg r h)⟩
    · simpa only [show cursor + (fuel+1) = cursor+1+fuel by omega] using st'
    · rw [copyRanges, ← mem]
      exact mem'
theorem call_framed :
  ∀ base s, CallEntry base s →
    ∃ t, stableState t = stableState s ∧ Traced base (callTrace base s) s t ∧
      t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.ms = none ∧
      t.regs.rax = (Quic.RangesRemove.status (count s).toNat (index s).toNat (capacity s).toNat).toBitVec ∧
      t.mem = callMemory s ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  intro base s initial
  obtain ⟨head, initStable, entrySteps, entryMem, entryLive, entryRegs, okay, denied⟩ :=
    entry_framed base s initial.image initial.live initial.pc initial.rejectCanonical initial.returnCanonical
  let i := (index s).toNat
  let n := count s
  have ambient (r : GPR) (h : preserved r) : head.regs.get r = s.regs.get r := by
    apply entryRegs <;> exact preserved_ne h (by simp [preserved])
  by_cases valid : accepted s
  · obtain ⟨pc, spaceReg, sp, indexReg, countReg, baseReg⟩ := okay valid
    have supported := initial.capacitySupported
    unfold supportedCapacity at supported
    have small : n.toNat ≤ 12 := by
      have h : n.toNat ≤ (capacity s).toNat := valid.1
      omega
    have publicIndex : i < n.toNat := valid.2
    have loopState : LoopHead base s i head := by
      refine ⟨?_, entryLive, pc, congrArg BitVec.toNat indexReg, countReg, baseReg, spaceReg, sp, ?_⟩
      · rw [entryMem]; exact initial.image
      · simp [returnAddress, entryMem, sp]
    let fuel := n.toNat - 1 - i
    have last : i + fuel < n.toNat := by dsimp [fuel]; omega
    have sourceLast : i + fuel < 12 := by omega
    obtain ⟨done, loopStable, loopSteps, loopState', loopMem, loopRegs⟩ :=
      allCopies fuel i head loopState initial small valid.1 last
    have exitTaken : done.regs.rcx.toNat ≤ (done.regs.rdx+1).toNat := by
      rw [loopState'.countReg, cursor_inc sourceLast loopState'.indexReg]
      dsimp [fuel] at *
      change n.toNat ≤ _
      omega
    have exitApart : ByteApart base done.regs.rdi := by
      rw [loopState'.spaceReg]
      exact initial.countApart
    have exitStack : StackByteApart done done.regs.rdi := by
      simp [StackByteApart, loopState'.spaceReg, loopState'.stack]
      exact initial.countStack
    have target : canonical (returnAddress done) = true :=
      loopState'.returnWord.symm ▸ initial.returnCanonical
    obtain ⟨result, exitStable, epilogue, ret, live, status, stack, mem, regs⟩ :=
      exit_framed base done loopState'.image loopState'.live loopState'.pc initial.exitCanonical target
        exitTaken exitApart exitStack
    have full : Traced base (callTrace base s) s result := by
      simp only [callTrace, if_pos (show (count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat from valid), List.append_assoc]
      rw [loopState'.spaceReg, loopState'.stack] at epilogue
      exact appendTrace entrySteps (appendTrace loopSteps epilogue)
    refine ⟨result, exitStable.trans (loopStable.trans initStable), full, ret.trans loopState'.returnWord, ?_, live, ?_, ?_, ?_⟩
    · rw [stack, loopState'.stack]
    · rw [status]
      have permitted : (count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat := valid
      simp [Quic.RangesRemove.status, permitted]
    · change _ = if n.toNat ≤ (capacity s).toNat ∧ i < n.toNat then
        (copyRanges s.regs.rdi i s.mem fuel).writeSize .b s.regs.rdi (Value.trunc .b (Value.trunc .d (Value.trunc .d n-1))) else s.mem
      rw [if_pos ⟨valid.1, publicIndex⟩, mem, loopState'.spaceReg, loopState'.countReg, loopMem, entryMem]
    · intro r h
      have same : result.regs.get r = done.regs.get r := by
        apply regs <;> exact preserved_ne h (by simp [preserved])
      exact same.trans ((loopRegs r h).trans (ambient r h))
  · obtain ⟨pc, stack, err⟩ := denied valid
    have run : Traced base (callTrace base s) s head := by
      simp only [callTrace, if_neg (show ¬ ((count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat) from valid)]
      exact entrySteps
    refine ⟨head, initStable, run, pc, stack, entryLive, ?_, ?_, ambient⟩
    · rw [err]
      have impossible : ¬ ((count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat) := valid
      simp [Quic.RangesRemove.status, impossible]
    · exact entryMem.trans (if_neg valid).symm

theorem call_traced : CallTraceExpected := by
  intro base s initial
  obtain ⟨t, _, rest⟩ := call_framed base s initial
  exact ⟨t, rest⟩

private theorem loopTrace_length (base space : Val) (cursor fuel : Nat) :
    (loopTrace base space cursor fuel).length = 12 * fuel := by
  induction fuel generalizing cursor with
  | zero => rfl
  | succ fuel ih =>
    change (iterationTrace base _ ++ loopTrace base space (cursor+1) fuel).length = _
    rw [List.length_append, ih]
    change 12 + 12 * fuel = _
    omega

theorem trace_length (base : Val) (s : Cpu) (supported : supportedCapacity (capacity s).toNat) :
    (callTrace base s).length = callSteps s ∧ callSteps s ≤ 74 := by
  unfold supportedCapacity at supported
  unfold callTrace callSteps entryTrace
  by_cases big : (capacity s).toNat < (count s).toNat
  · have denied : ¬ ((count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat) := by omega
    simp [big, denied, preloadTrace, rejectTrace]
  · by_cases past : (count s).toNat ≤ (index s).toNat
    · have denied : ¬ ((count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat) := by omega
      simp [big, past, denied, preloadTrace, safeTrace, rejectTrace]
    · have allowed : (count s).toNat ≤ (capacity s).toNat ∧ (index s).toNat < (count s).toNat := by omega
      simp [big, past, allowed, preloadTrace, safeTrace, loopTrace_length, exitTrace]
      omega

theorem call : CallExpected := by
  intro base s initial
  obtain ⟨t, trace, rest⟩ := call_traced base s initial
  obtain ⟨length, bound⟩ := trace_length base s initial.capacitySupported
  exact ⟨t, length ▸ traced_steps trace, bound, rest⟩

theorem observed_trace : ObservedTraceExpected := by
  intro base s t si ti space indexPtr stack counts indices capacities returnWord
  obtain ⟨u, runS, returnS, _⟩ := call_traced base s si
  obtain ⟨v, runT, returnT, _⟩ := call_traced base t ti
  have same : callTrace base s = callTrace base t := by
    simp only [callTrace, entryTrace, preloadTrace, space, indexPtr, stack, counts, indices, capacities]
  exact ⟨callTrace base s, u, v, runS, same.symm ▸ runT, returnS.trans (returnWord.trans returnT.symm)⟩

end Quic.RangesRemove.X86_64
