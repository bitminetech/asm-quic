import Expected.QuicHpMaskARM64Setup
import Std.Tactic.BVDecide

namespace Quic.HpMask.ARM64
open Arm64

private theorem permWrite8 (m : Memory) (p q : Address) (v : BitVec 8) :
    (m.write8 p v).perm q = m.perm q := by
  by_cases eq : q = p
  · subst q
    cases h : m.cells p with
    | none => simp [Memory.perm, Memory.write8, Memory.rawPerm, h]
    | some cell =>
      rcases cell with ⟨p, b⟩
      cases p <;> simp [Memory.perm, Memory.write8, Memory.rawPerm, Perm.rwx, h]
  · simp [Memory.perm, Memory.write8, eq]

private theorem allPermWrite8 (m : Memory) (p q : Address) (v : BitVec 8) (n : Nat)
    (test : Option Perm → Bool) : (m.write8 p v).allPerm test q n = m.allPerm test q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, permWrite8, ih]

private theorem canWriteWord (m : Memory) (p q : Address) (v : Address) (n : Nat) :
    (m.write64 p v).canWrite q n = m.canWrite q n := by
  simp [Memory.canWrite, Memory.write64, allPermWrite8]

private theorem noLazyWrite8 (m : Memory) (p q : Address) (v : BitVec 8)
    (h : m.isLazyFree q = false) : (m.write8 p v).isLazyFree q = false := by
  by_cases eq : q = p
  · subst q
    cases hp : m.rawPerm p <;> simp [Memory.isLazyFree, Memory.write8, hp]
  · simpa [Memory.isLazyFree, Memory.write8, eq] using h

private theorem noLazyRangeWrite8 (m : Memory) (p q : Address) (v : BitVec 8) (n : Nat)
    (h : m.allNoLazyFree q n = true) : (m.write8 p v).allNoLazyFree q n = true := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih _ h.2⟩
    have no := noLazyWrite8 m p q v (by simpa using h.1)
    simp [no]

private theorem canReadWrite8 (m : Memory) (p q : Address) (v : BitVec 8) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 p v).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true, allPermWrite8] at h ⊢
  exact ⟨h.1, noLazyRangeWrite8 m p q v n h.2⟩

private theorem canReadWord (m : Memory) (p q : Address) (v : Address) (n : Nat)
    (h : m.canRead q n = true) : (m.write64 p v).canRead q n = true := by
  simp only [Memory.write64]
  repeat apply canReadWrite8
  exact h

private theorem add_with_carry_clear (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem add_with_carry_sub (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  bv_decide

private theorem subAligned (sp off : BitVec 64) (a : sp &&& 15#64 = 0#64)
    (b : off &&& 15#64 = 0#64) : (sp - off) &&& 15#64 = 0#64 := by
  bv_decide

theorem setup_decode (profile : Profile) :
    ((words profile).take 27).map Arm64.decode = setupInstructions.map some := by
  cases profile <;> decide

private def frameOne (s : State) : State :=
  let frame := s.sp - 96#64
  { s with
    sp := frame
    pc := s.pc + 4#64
    mem := (s.mem.write64 frame (s.readReg64 (.gpr 29))).write64 (frame + 8#64) (s.readReg64 .lr) }

private def frameTwo (s : State) : State :=
  ((frameOne s).writeReg64 (.gpr 29) (s.sp - 96#64)).advancePC

private def savePair (s : State) (low high : BitVec 5) (off : Address) : State :=
  let mem := s.mem.write64 (s.sp + off) (s.readReg64 (.gpr low))
  (s.setMem (mem.write64 (s.sp + off + 8#64) (s.readReg64 (.gpr high)))).advancePC

private theorem pair_effect (s : State) (low high : BitVec 5) (off : Int)
    (aligned : s.sp &&& 15#64 = 0#64)
    (w0 : s.mem.canWrite (s.sp + (↑off : Address)) 8 = true)
    (w1 : s.mem.canWrite (s.sp + (↑off : Address) + 8#64) 8 = true) :
    execInstWithSvc noSyscalls (.stp .W64 (.gpr low) (.gpr high) (.Offset .sp off)) s =
      savePair s low high ((↑off : Address)) := by
  simp [savePair, execInstWithSvc, evalAddrMode, checkAddrSPAligned, MemWidth.bytes,
    checkRegSPAligned, AddrMode.baseReg, State.spAligned, State.readReg64,
    Memory.writeSized, aligned, w0, w1]

private def afterFrame (s : State) : State :=
  { s.writeReg64 (.gpr 29) (s.sp - 96#64) with
    sp := s.sp - 192#64, pc := s.pc + 32#64, mem := savedMemory s }

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem frame_effect (s : State) (ready : SetupReady s) :
    ((setupInstructions.take 8).foldl (fun t instr => execInstWithSvc noSyscalls instr t) s) =
      afterFrame s := by
  obtain ⟨aligned, lower, loadLo, loadHi, grants⟩ := ready
  have rootAligned : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
  have saveAligned := subAligned s.sp 96#64 rootAligned (by decide)
  have scratchAligned := subAligned s.sp 192#64 rootAligned (by decide)
  have sub96 (a : BitVec 64) : (AddWithCarry64 a 18446744073709551519#64 true).1 = a - 96#64 :=
    add_with_carry_sub a 96#64
  change s.mem.canRead (s.regs.regs 1#5) 8 = true at loadLo
  change s.mem.canRead (s.regs.regs 1#5 + 8#64) 8 = true at loadHi
  have g12 : s.mem.canWrite (s.sp - 96#64 + 0#64) 8 = true := by
    have eq : s.sp - 96#64 + 0#64 = s.sp - 192#64 + 96#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [eq]
    exact grants 12 (by decide)
  have g13 : s.mem.canWrite (s.sp - 96#64 + 8#64) 8 = true := by
    have eq : s.sp - 96#64 + 8#64 = s.sp - 192#64 + 104#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [eq]
    exact grants 13 (by decide)
  have g14 : s.mem.canWrite (s.sp - 96#64 + 16#64) 8 = true := by
    have eq : s.sp - 96#64 + 16#64 = s.sp - 192#64 + 112#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [eq]
    exact grants 14 (by decide)
  have g15 : s.mem.canWrite (s.sp - 96#64 + 24#64) 8 = true := by
    have eq : s.sp - 96#64 + 24#64 = s.sp - 192#64 + 120#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [eq]
    exact grants 15 (by decide)
  have g16 : s.mem.canWrite (s.sp - 96#64 + 32#64) 8 = true := by
    have eq : s.sp - 96#64 + 32#64 = s.sp - 192#64 + 128#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [eq]
    exact grants 16 (by decide)
  have g17 : s.mem.canWrite (s.sp - 96#64 + 40#64) 8 = true := by
    have eq : s.sp - 96#64 + 40#64 = s.sp - 192#64 + 136#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [eq]
    exact grants 17 (by decide)
  have g18 : s.mem.canWrite (s.sp - 96#64 + 48#64) 8 = true := by
    have eq : s.sp - 96#64 + 48#64 = s.sp - 192#64 + 144#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [eq]
    exact grants 18 (by decide)
  have g19 : s.mem.canWrite (s.sp - 96#64 + 56#64) 8 = true := by
    have eq : s.sp - 96#64 + 56#64 = s.sp - 192#64 + 152#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [eq]
    exact grants 19 (by decide)
  have g20 : s.mem.canWrite (s.sp - 96#64 + 64#64) 8 = true := by
    have eq : s.sp - 96#64 + 64#64 = s.sp - 192#64 + 160#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [eq]
    exact grants 20 (by decide)
  have g21 : s.mem.canWrite (s.sp - 96#64 + 72#64) 8 = true := by
    have eq : s.sp - 96#64 + 72#64 = s.sp - 192#64 + 168#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [eq]
    exact grants 21 (by decide)
  have g22 : s.mem.canWrite (s.sp - 96#64 + 80#64) 8 = true := by
    have eq : s.sp - 96#64 + 80#64 = s.sp - 192#64 + 176#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [eq]
    exact grants 22 (by decide)
  have g23 : s.mem.canWrite (s.sp - 96#64 + 88#64) 8 = true := by
    have eq : s.sp - 96#64 + 88#64 = s.sp - 192#64 + 184#64 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [eq]
    exact grants 23 (by decide)
  have pre (a : BitVec 64) : a + 18446744073709551520#64 = a - 96#64 := by bv_decide
  simp [BitVec.add_zero] at g12
  have one :
      execInstWithSvc noSyscalls (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s =
        frameOne s := by
    simp [frameOne, execInstWithSvc, evalAddrMode, checkAddrSPAligned, MemWidth.bytes,
      checkRegSPAligned, AddrMode.baseReg, State.spAligned, State.writeReg64, State.setMem,
      State.advancePC, State.readReg64, rootAligned, pre, g12, g13, Memory.writeSized]
  have two :
      execInstWithSvc noSyscalls (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (frameOne s) =
        frameTwo s := by
    simp [frameTwo, frameOne, execInstWithSvc, add_with_carry_clear, evalAddSub,
      execAddSubImm, State.readReg64, State.readReg, State.writeReg]
  let t2 := frameTwo s
  let t3 := savePair t2 19 20 16
  have h3 : execInstWithSvc noSyscalls
      (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) t2 = t3 := by
    refine pair_effect t2 19 20 16 ?_ ?_ ?_
    · exact saveAligned
    · simpa [frameOne, frameTwo, t2, savePair, State.setMem, State.advancePC,
        State.writeReg64, canWriteWord, BitVec.add_assoc] using g14
    · simpa [frameOne, frameTwo, t2, savePair, State.setMem, State.advancePC,
        State.writeReg64, canWriteWord, BitVec.add_assoc] using g15
  let t4 := savePair t3 21 22 32
  have h4 : execInstWithSvc noSyscalls
      (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) t3 = t4 := by
    refine pair_effect t3 21 22 32 ?_ ?_ ?_
    · exact saveAligned
    · simpa [frameOne, frameTwo, t2, t3, savePair, State.setMem, State.advancePC,
        State.writeReg64, canWriteWord, BitVec.add_assoc] using g16
    · simpa [frameOne, frameTwo, t2, t3, savePair, State.setMem, State.advancePC,
        State.writeReg64, canWriteWord, BitVec.add_assoc] using g17
  let t5 := savePair t4 23 24 48
  have h5 : execInstWithSvc noSyscalls
      (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) t4 = t5 := by
    refine pair_effect t4 23 24 48 ?_ ?_ ?_
    · exact saveAligned
    · simpa [frameOne, frameTwo, t2, t3, t4, savePair, State.setMem, State.advancePC,
        State.writeReg64, canWriteWord, BitVec.add_assoc] using g18
    · simpa [frameOne, frameTwo, t2, t3, t4, savePair, State.setMem, State.advancePC,
        State.writeReg64, canWriteWord, BitVec.add_assoc] using g19
  let t6 := savePair t5 25 26 64
  have h6 : execInstWithSvc noSyscalls
      (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) t5 = t6 := by
    refine pair_effect t5 25 26 64 ?_ ?_ ?_
    · exact saveAligned
    · simpa [frameOne, frameTwo, t2, t3, t4, t5, savePair, State.setMem, State.advancePC,
        State.writeReg64, canWriteWord, BitVec.add_assoc] using g20
    · simpa [frameOne, frameTwo, t2, t3, t4, t5, savePair, State.setMem, State.advancePC,
        State.writeReg64, canWriteWord, BitVec.add_assoc] using g21
  let t7 := savePair t6 27 28 80
  have h7 : execInstWithSvc noSyscalls
      (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) t6 = t7 := by
    refine pair_effect t6 27 28 80 ?_ ?_ ?_
    · exact saveAligned
    · simpa [frameOne, frameTwo, t2, t3, t4, t5, t6, savePair, State.setMem, State.advancePC,
        State.writeReg64, canWriteWord, BitVec.add_assoc] using g22
    · simpa [frameOne, frameTwo, t2, t3, t4, t5, t6, savePair, State.setMem, State.advancePC,
        State.writeReg64, canWriteWord, BitVec.add_assoc] using g23
  have eight : execInstWithSvc noSyscalls (.addSubImm .W64 .SUB .sp .sp 96 false) t7 =
      afterFrame s := by
    simp [t7, t6, t5, t4, t3, t2, frameOne, frameTwo, savePair, afterFrame, savedMemory,
      execInstWithSvc, evalAddSub, execAddSubImm, State.setMem, State.advancePC, State.readReg64, State.readReg, State.writeReg,
      State.writeReg64, RegFile.write, RegFile.read, sub96, BitVec.sub_sub, BitVec.add_assoc]
  simp only [setupInstructions, List.take, List.foldl]
  rw [one, two, h3, h4, h5, h6, h7, eight]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem setup_effect : SetupExpected := by
  intro s ready
  have frame := frame_effect s ready
  obtain ⟨aligned, _, loadLo, loadHi, grants⟩ := ready
  have rootAligned : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
  have scratchAligned := subAligned s.sp 192#64 rootAligned (by decide)
  change s.mem.canRead (s.regs.regs 1#5) 8 = true at loadLo
  change s.mem.canRead (s.regs.regs 1#5 + 8#64) 8 = true at loadHi
  have split :
      setupInstructions = setupInstructions.take 8 ++ setupInstructions.drop 8 := by decide
  rw [setup, split, List.foldl_append, frame]
  have g0 : s.mem.canWrite (s.sp - 192#64 + 0#64) 8 = true := grants 0 (by decide)
  have g1 : s.mem.canWrite (s.sp - 192#64 + 8#64) 8 = true := grants 1 (by decide)
  have g2 : s.mem.canWrite (s.sp - 192#64 + 16#64) 8 = true := grants 2 (by decide)
  have g3 : s.mem.canWrite (s.sp - 192#64 + 24#64) 8 = true := grants 3 (by decide)
  have g4 : s.mem.canWrite (s.sp - 192#64 + 32#64) 8 = true := grants 4 (by decide)
  have g5 : s.mem.canWrite (s.sp - 192#64 + 40#64) 8 = true := grants 5 (by decide)
  have g10 : s.mem.canWrite (s.sp - 192#64 + 80#64) 8 = true := grants 10 (by decide)
  have g11 : s.mem.canWrite (s.sp - 192#64 + 88#64) 8 = true := grants 11 (by decide)
  simp [BitVec.add_zero] at g0
  have savedRead (p : Address) (readable : s.mem.canRead p 8 = true) :
      (savedMemory s).canRead p 8 = true := by
    simp only [savedMemory]
    repeat apply canReadWord
    exact readable
  have savedLo := savedRead _ loadLo
  have savedHi := savedRead _ loadHi
  simp [savedMemory, State.readReg64, RegFile.read] at savedLo savedHi
  simp (config := { maxSteps := 75000 }) [afterFrame, setupInstructions, execInstWithSvc, setupMemory, savedMemory,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setMem,
    State.advancePC, evalAddrMode, checkAddrSPAligned, MemWidth.bytes,
    RegFile.read, RegFile.write, checkRegSPAligned, AddrMode.baseReg, State.spAligned,
    evalAddSub, execLogicalShift, evalLogical, execMoveWide, execAddSubImm,
    add_with_carry_clear, canWriteWord, savedLo, savedHi, scratchAligned, shiftVal, shift64,
    g0, g1, g2, g3, g4, g5, g10, g11,
    BitVec.add_assoc, BitVec.sub_sub, Memory.writeSized, Memory.readSized]
  <;> try rfl

end Quic.HpMask.ARM64
