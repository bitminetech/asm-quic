import Expected.QuicRangeRemoveX86Call
import Proofs.QuicRangeRemoveX86Entry

namespace Quic.RangeRemove.X86_64
open X86

private theorem appendSteps {p : Val} {a b c : Cpu} {n m : Nat}
    (h : CountedSteps p n a b) (later : CountedSteps p m b c) :
    CountedSteps p (m+n) a c := by
  induction h with
  | zero => exact later
  | next f loaded _ ih => exact .next f loaded (ih later)

private theorem source_eq {s : Cpu} {space : Val} {cursor : Nat}
    (small : cursor < 12) (cursorReg : (s.regs.rsi).toNat = cursor)
    (baseReg : s.regs.rcx = space + 80) :
    rangeSource s = rangeAddr space (cursor + 1) := by
  unfold rangeSource rangeAddr
  change s.regs.rcx + ((s.regs.rsi + 1) <<< (4 : Nat)) = _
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
    (cur : (s.regs.rsi).toNat = cursor) : (s.regs.rsi + 1).toNat = cursor + 1 := by
  rw [BitVec.toNat_add, cur]
  exact Nat.mod_eq_of_lt (by change cursor+1 < 2^64; omega)

private theorem preserved_ne {r bad : GPR} (h : preserved r) (n : ¬ preserved bad) : r ≠ bad := by
  intro e
  exact n (e ▸ h)

private structure LoopHead (base : Val) (initial : Cpu) (cursor : Nat) (s : Cpu) : Prop where
  image : HasImage base s.mem
  live : s.ms = none
  pc : s.rip = addr base 22
  indexReg : s.regs.rsi.toNat = cursor
  countReg : s.regs.rdx = count initial
  baseReg : s.regs.rcx = initial.regs.rdi + 80
  spaceReg : s.regs.rdi = initial.regs.rdi
  stack : s.regs.rsp = initial.regs.rsp
  returnWord : returnAddress s = returnAddress initial

private theorem copyStep {base : Val} {initial s : Cpu} {cursor : Nat}
    (state : LoopHead base initial cursor s) (premises : CallEntry base initial)
    (small : (count initial).toNat ≤ 12) (before : cursor + 1 < (count initial).toNat) :
    ∃ t, CountedSteps base 12 s t ∧ LoopHead base initial (cursor+1) t ∧
      t.mem = copyRange s.mem initial.regs.rdi cursor ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  let space := initial.regs.rdi
  have bound : cursor < 12 := by omega
  have src := source_eq bound state.indexReg state.baseReg
  have dst := word_sub16 space cursor
  have dstHi := word_sub8 space cursor
  obtain ⟨loCode, loStack⟩ := premises.endpoints cursor bound 0 (.inl rfl)
  obtain ⟨hiCode, hiStack⟩ := premises.endpoints cursor bound 8 (.inr rfl)
  have more : (s.regs.rsi+1).toNat < s.regs.rdx.toNat := by
    rw [state.countReg, cursor_inc bound state.indexReg]
    exact before
  have lowApart : Apart base (rangeSource s-16) := by
    rw [src, dst]
    simpa using loCode
  have highApart : Apart base (rangeSource s-8) := by
    rw [src, dstHi]
    exact hiCode
  obtain ⟨t, steps, pc, live, mem, incr, regs⟩ :=
    iteration base s state.image state.live state.pc premises.loopCanonical more lowApart highApart
  have image' : HasImage base t.mem := by
    rw [mem]
    simp only [shiftRAM]
    apply keepImage base _ _ _ _ highApart
    exact keepImage base _ _ _ state.image lowApart
  have same (r : GPR) (a : r ≠ .rax) (b : r ≠ .r8) (c : r ≠ .r9) (d : r ≠ .rsi) :
      t.regs.get r = s.regs.get r := regs r a b c d
  have stackSame : t.regs.rsp = s.regs.rsp := same .rsp (by decide) (by decide) (by decide) (by decide)
  have memEq : t.mem = copyRange s.mem space cursor := by
    simp only [mem, shiftRAM, copyRange, src]
    change _ = (_ : Mem)
    dsimp only [space] at dst dstHi
    rw [dst, dstHi]
  refine ⟨t, steps, ⟨image', live, pc, ?_, ?_, ?_, ?_, stackSame.trans state.stack, ?_⟩, memEq, ?_⟩
  · rw [incr]
    exact cursor_inc bound state.indexReg
  · exact (same .rdx (by decide) (by decide) (by decide) (by decide)).trans state.countReg
  · exact (same .rcx (by decide) (by decide) (by decide) (by decide)).trans state.baseReg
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
    (bound : (count initial).toNat ≤ 12) (last : cursor + fuel < (count initial).toNat) :
    ∃ t, CountedSteps base (12 * fuel) s t ∧
      LoopHead base initial (cursor + fuel) t ∧
      t.mem = copyRanges initial.regs.rdi cursor s.mem fuel ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  induction fuel generalizing cursor s with
  | zero => exact ⟨s, .zero s, state, rfl, fun _ _ => rfl⟩
  | succ fuel ih =>
    obtain ⟨stepState, one, st, mem, reg⟩ := copyStep state premises bound (by omega)
    obtain ⟨t, steps, st', mem', reg'⟩ := ih (cursor+1) stepState st (by omega)
    have countEq : 12 * (fuel+1) = 12 * fuel + 12 := by omega
    refine ⟨t, countEq ▸ appendSteps one steps, ?_, ?_, fun r h => (reg' r h).trans (reg r h)⟩
    · simpa only [show cursor + (fuel+1) = cursor+1+fuel by omega] using st'
    · rw [copyRanges, ← mem]
      exact mem'
theorem call : CallExpected := by
  intro base s initial
  obtain ⟨head, entrySteps, entryMem, entryLive, entryRegs, okay, denied⟩ :=
    entry base s initial.image initial.live initial.pc initial.rejectCanonical initial.returnCanonical
  let i := (index s).toNat
  let n := count s
  have ambient (r : GPR) (h : preserved r) : head.regs.get r = s.regs.get r := by
    apply entryRegs <;> exact preserved_ne h (by simp [preserved])
  by_cases valid : accepted s
  · obtain ⟨pc, spaceReg, sp, indexReg, countReg, baseReg⟩ := okay valid
    have small : n.toNat ≤ 12 := valid.1
    have publicIndex : i < n.toNat := valid.2
    have loopState : LoopHead base s i head := by
      refine ⟨?_, entryLive, pc, congrArg BitVec.toNat indexReg, countReg, baseReg, spaceReg, sp, ?_⟩
      · rw [entryMem]; exact initial.image
      · simp [returnAddress, entryMem, sp]
    let fuel := n.toNat - 1 - i
    have last : i + fuel < n.toNat := by dsimp [fuel]; omega
    have sourceLast : i + fuel < 12 := by omega
    obtain ⟨done, loopSteps, loopState', loopMem, loopRegs⟩ :=
      allCopies fuel i head loopState initial small last
    have exitTaken : done.regs.rdx.toNat ≤ (done.regs.rsi+1).toNat := by
      rw [loopState'.countReg, cursor_inc sourceLast loopState'.indexReg]
      dsimp [fuel] at *
      change n.toNat ≤ _
      omega
    have exitApart : Apart base (done.regs.rdi+72) := by
      rw [loopState'.spaceReg]
      exact initial.countApart
    have exitStack : StackApart done (done.regs.rdi+72) := by
      simp [StackApart, loopState'.spaceReg, loopState'.stack]
      exact initial.countStack
    have target : canonical (returnAddress done) = true :=
      loopState'.returnWord.symm ▸ initial.returnCanonical
    obtain ⟨result, epilogue, ret, live, status, stack, mem, regs⟩ :=
      exit base done loopState'.image loopState'.live loopState'.pc initial.exitCanonical target
        exitTaken exitApart exitStack
    have length : callSteps s = 14 + 12 * fuel := by
      change (if 12 < n.toNat then 6 else if n.toNat ≤ i then 8 else _) = _
      rw [if_neg (Nat.not_lt_of_ge small), if_neg (Nat.not_le_of_gt publicIndex)]
    have runEntry : CountedSteps base 7 s head := by
      change (if 12 < n.toNat then _ else if n.toNat ≤ i then _ else _) at entrySteps
      rw [if_neg (Nat.not_lt_of_ge small), if_neg (Nat.not_le_of_gt publicIndex)] at entrySteps
      exact entrySteps
    have joined := appendSteps runEntry (appendSteps loopSteps epilogue)
    have full : CountedSteps base (callSteps s) s result := by
      rw [length, show 14 + 12 * fuel = 7 + 12 * fuel + 7 by omega]
      exact joined
    refine ⟨result, full, ?_, ret.trans loopState'.returnWord, ?_, live, ?_, ?_, ?_⟩
    · rw [length]
      dsimp [fuel]
      omega
    · rw [stack, loopState'.stack]
    · rw [status]
      have permitted : (count s).toNat ≤ capacity ∧ (index s).toNat < (count s).toNat := valid
      simp [Quic.RangeRemove.status, permitted]
    · change _ = if n.toNat ≤ 12 ∧ i < n.toNat then
        (copyRanges s.regs.rdi i s.mem fuel).writeSize .q (s.regs.rdi+72) (n-1) else s.mem
      rw [if_pos ⟨small, publicIndex⟩, mem, loopState'.spaceReg, loopState'.countReg, loopMem, entryMem]
    · intro r h
      have same : result.regs.get r = done.regs.get r := by
        apply regs <;> exact preserved_ne h (by simp [preserved])
      exact same.trans ((loopRegs r h).trans (ambient r h))
  · obtain ⟨pc, stack, err⟩ := denied valid
    have run : CountedSteps base (callSteps s) s head := by
      change CountedSteps base (if 12 < n.toNat then 6 else if n.toNat ≤ i then 8 else 14+12*(n.toNat-1-i)) s head
      change (if 12 < n.toNat then _ else if n.toNat ≤ i then _ else _) at entrySteps
      change ¬(n.toNat ≤ 12 ∧ i < n.toNat) at valid
      by_cases high : 12 < n.toNat
      · rw [if_pos high] at ⊢ entrySteps
        exact entrySteps
      · have past : n.toNat ≤ i := by
          by_cases past : n.toNat ≤ i
          · exact past
          · exact False.elim (valid ⟨by omega, by omega⟩)
        rw [if_neg high, if_pos past] at ⊢ entrySteps
        exact entrySteps
    refine ⟨head, run, ?_, pc, stack, entryLive, ?_, ?_, ambient⟩
    · change (if 12 < n.toNat then 6 else if n.toNat ≤ i then 8 else 14 + 12*(n.toNat-1-i)) ≤ _
      split <;> (try split) <;> omega
    · rw [err]
      have impossible : ¬ ((count s).toNat ≤ capacity ∧ (index s).toNat < (count s).toNat) := valid
      simp [Quic.RangeRemove.status, impossible]
    · exact entryMem.trans (if_neg valid).symm

end Quic.RangeRemove.X86_64
