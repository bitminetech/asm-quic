import Std.Tactic.BVDecide
import Requirements.QuicCCLostARM64
import Proofs.QuicCCLostReference

namespace Quic.CCLost.ARM64

open Arm64

theorem image_decodes : words.map decode = instructions.map some := by decide +kernel

theorem fetchInstruction {base : Word} {m : Memory} (loaded : HasImage base m)
    (i : Fin words.length) :
    (program base).fetchMem m (relativeAddress base (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) image_decodes
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  simp only [program, Program.fetchMem, aligned, executable, word, decodes, Bool.not_true]
  rfl

theorem stableCell (m : Memory) (p a value : Word)
    (apart : ∀ i, i < 8 → a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p value).cells a = m.cells a := by
  have h0 := apart 0 (by decide)
  have h1 := apart 1 (by decide)
  have h2 := apart 2 (by decide)
  have h3 := apart 3 (by decide)
  have h4 := apart 4 (by decide)
  have h5 := apart 5 (by decide)
  have h6 := apart 6 (by decide)
  have h7 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7, if_false]

theorem stableAll {m n : Memory} (a : Word) (width : Nat)
    (cells : ∀ i, i < width → m.cells (a + BitVec.ofNat 64 i) = n.cells (a + BitVec.ofNat 64 i)) :
    (∀ p, m.allPerm p a width = n.allPerm p a width) ∧
    m.allNoLazyFree a width = n.allNoLazyFree a width := by
  induction width generalizing a with
  | zero => simp [Memory.allPerm, Memory.allNoLazyFree]
  | succ width ih =>
    have head := cells 0 (by omega)
    change m.cells (a + 0#64) = n.cells (a + 0#64) at head
    simp only [BitVec.add_zero] at head
    have tail : ∀ i, i < width → m.cells (a + 1#64 + BitVec.ofNat 64 i) =
        n.cells (a + 1#64 + BitVec.ofNat 64 i) := by
      intro i hi
      simpa only [instructions, BitVec.add_assoc, ← BitVec.ofNat_add] using cells (1 + i) (by omega)
    have ⟨perm, lazy⟩ := ih (a + 1#64) tail
    simp only [Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, head, perm, lazy,
      and_self, implies_true]

theorem wordStable (m : Memory) (p a value : Word) (apart : Apart a 8 p 8) :
    (m.write64 p value).canRead a 8 = m.canRead a 8 ∧
    (m.write64 p value).canWrite a 8 = m.canWrite a 8 ∧
    (m.write64 p value).read64 a = m.read64 a := by
  have cells (i : Nat) (hi : i < 8) := stableCell m p (a + BitVec.ofNat 64 i) value
    (fun j hj => apart i hi j hj)
  have ⟨perm, lazy⟩ := stableAll a 8 cells
  simp only [Memory.canRead, Memory.canWrite, perm, lazy]
  simp only [true_and, Memory.read64, Memory.read8, cells 0 (by decide), cells 1 (by decide),
    cells 2 (by decide), cells 3 (by decide), cells 4 (by decide), cells 5 (by decide),
    cells 6 (by decide), cells 7 (by decide)]

theorem offsetApart (conn a : Word) (offset : Nat) (bound : offset + 8 ≤ connectionSize)
    (separate : Apart conn connectionSize a n) :
    Apart a n (conn + BitVec.ofNat 64 offset) 8 := by
  intro i hi j hj eq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  exact separate (offset + j) (by omega) i hi eq.symm

theorem fieldsApart (conn : Word) (a b : Nat)
    (bounds : a + 8 ≤ b ∨ b + 8 ≤ a) (ha : a + 8 ≤ 0x9d8) (hb : b + 8 ≤ 0x9d8) :
    Apart (conn + BitVec.ofNat 64 a) 8 (conn + BitVec.ofNat 64 b) 8 := by
  intro i hi j hj eq
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have cancel : ∀ x y : Word, conn + x = conn + y → x = y := by intro x y h; bv_decide
  have h := congrArg BitVec.toNat (cancel _ _ eq)
  simp only [BitVec.toNat_ofNat] at h
  omega

theorem stableImage (base p : Word) (m : Memory) (value : Word) (loaded : HasImage base m)
    (apart : Apart base 64 p 8) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := relativeAddress base (4 * i.val)
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a relativeAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 16 := i.isLt
    exact apart (4 * i.val + j) (by omega) k hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 p value).canExec a 4 = true ∧ (m.write64 p value).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

theorem wordLoad (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (s.readReg64 (.gpr b) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

theorem wordStore (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr b) + off) (s.readReg64 (.gpr d)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]

def compareFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem compareCarry (a b : Word) : (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem compareZero (a b : Word) : (compareFlags a b).z = decide (a.toNat = b.toNat) := by
  let sum : BitVec 65 := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    have maxA := a.isLt
    have maxB := b.isLt
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (sum.setWidth 64 == 0#64) = _
  have resultNat : (sum.setWidth 64).toNat = (2^64 - b.toNat + a.toNat) % 2^64 := by
    rw [BitVec.toNat_setWidth, sumNat]
  by_cases h : a.toNat = b.toNat
  · have he : sum.setWidth 64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have bounded := b.isLt
      rw [resultNat]
      change _ = 0
      omega
    simp [he, h]
  · have he : sum.setWidth 64 ≠ 0#64 := by
      intro hzero
      have result := congrArg BitVec.toNat hzero
      rw [resultNat] at result
      change _ = 0 at result
      have maxA := a.isLt
      have maxB := b.isLt
      omega
    simp [he, h]

theorem compareInstruction (base : Word) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 4) .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 (.gpr 3)) (s.readReg64 (.gpr 4)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, compareFlags, shiftVal, shift64,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPState]

theorem branchLS (base : Word) (s : State) (a b : Word)
    (flags : s.pstate = compareFlags a b) :
    (program base).evalInst (.bCond .LS 44) s =
      if b.toNat < a.toNat then s.advancePC else s.setPC (s.pc + 44) := by
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, compareZero]
  by_cases h : b.toNat < a.toNat
  · simp [h, Nat.le_of_lt h, Nat.ne_of_gt h]
  · by_cases e : a.toNat = b.toNat
    · simp [e]
    · have lt : a.toNat < b.toNat := by omega
      simp [h, e, Nat.not_le_of_gt lt]

theorem branchCS (base : Word) (s : State) (a b : Word)
    (flags : s.pstate = compareFlags a b) :
    (program base).evalInst (.bCond .CS 8) s =
      if a.toNat < b.toNat then s.advancePC else s.setPC (s.pc + 8) := by
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, decide_eq_true_eq]
  by_cases h : a.toNat < b.toNat <;> simp [h, Nat.le_of_not_gt, Nat.not_le_of_gt]

theorem shiftInstruction (base : Word) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM (.gpr 3) (.gpr 3) 1 63) s =
      (s.writeReg64 (.gpr 3) (s.readReg64 (.gpr 3) >>> 1)).advancePC := by
  have shift (v : Word) : evalBitfield .W64 .UBFM v v 1 63 = v >>> 1 := by
    rfl
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, shift]

theorem addZero (w : Word) : w + (0 : Word) = w := BitVec.add_zero w

theorem prepend {base : Word} {s t u : State} {trace : List TraceEvent} (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base (4 * i.val))
    (next : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t)
    (tail : Fetched (program base) t trace u) :
    Fetched (program base) s (observe s (instructions[i.val]'(by exact i.isLt)) :: trace) u := by
  apply Fetched.next running
  · rw [pc]
    exact fetchInstruction loaded i
  · rw [next]
    exact tail

theorem moveWideInstruction (base : Word) (s : State) (d : BitVec 5) (value : BitVec 16) :
    (program base).evalInst (.moveWide .W64 .MOVZ (.gpr d) value 0) s =
      (s.writeReg64 (.gpr d) (value.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.writeReg]

theorem returnInstruction (base : Word) (s : State) :
    (program base).evalInst (.ret (.gpr 30)) s = s.setPC (s.readReg64 (.gpr 30)) := rfl

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 1024 in
set_option maxHeartbeats 6000000 in
theorem replayNoReaction (base : Word) (s : State) (e : Entry base s)
    (epoch : ¬ newEpoch (before s) (sent s)) :
    ∃ t, Fetched (program base) s (expectedTrace base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 16 := by
  have branch1 : ¬ ((before s).recovery.toNat < (sent s).toNat) := epoch
  let s1 := (s.writeReg64 (.gpr 3) (sent s)).advancePC
  let s2 := (s1.writeReg64 (.gpr 4) (before s).recovery).advancePC
  let s3 := (s2.setPState (compareFlags (sent s) (before s).recovery)).advancePC
  let s4 := s3.setPC (s3.pc + 44)
  let s14 := s4
  let s15 := (s14.writeReg64 (.gpr 0) 0).advancePC
  let s16 := s15.setPC (s.readReg64 (.gpr 30))
  refine ⟨s16, ?_, ?_, ?_, ?_⟩
  · simp only [expectedTrace, epoch, if_neg, List.cons_append, List.nil_append]
    have step0 : (program base).evalInst (instructions[0]'(by decide)) s = s1 := by
      change (program base).evalInst _ s = s1
      have h := wordLoad base s 3 1 0 (by
        simpa only [instructions, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero] using e.readSent)
      simpa only [instructions, s1, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot] using h
    have prefix0 {trace : List TraceEvent} (tail : Fetched (program base) s1 trace s16) :=
      prepend ⟨0, by decide⟩ (s := s) e.image
      (by simpa only [State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step0 tail
    have step1 : (program base).evalInst (instructions[1]'(by decide)) s1 = s2 := by
      change (program base).evalInst _ s1 = s2
      have h := wordLoad base s1 4 0 recoveryOffset (by
        simpa only [instructions, s1, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero] using e.readRecovery)
      simpa only [instructions, s2, s1, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot] using h
    have prefix1 {trace : List TraceEvent} (tail : Fetched (program base) s2 trace s16) :=
      prepend ⟨1, by decide⟩ (s := s1) e.image
      (by simpa only [s1, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step1 tail
    have step2 : (program base).evalInst (instructions[2]'(by decide)) s2 = s3 := by
      change (program base).evalInst _ s2 = s3
      simpa only [instructions, s3, s1, s2, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using compareInstruction base s2
    have prefix2 {trace : List TraceEvent} (tail : Fetched (program base) s3 trace s16) :=
      prepend ⟨2, by decide⟩ (s := s2) e.image
      (by simpa only [s1, s2, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step2 tail
    have step3 : (program base).evalInst (instructions[3]'(by decide)) s3 = s4 := by
      change (program base).evalInst _ s3 = s4
      have h := branchLS base s3 (sent s) (before s).recovery rfl
      simpa only [instructions, s4, branch1, if_pos, if_neg] using h
    have prefix3 {trace : List TraceEvent} (tail : Fetched (program base) s4 trace s16) :=
      prepend ⟨3, by decide⟩ (s := s3) e.image
      (by simpa only [s1, s2, s3, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step3 tail
    have step14 : (program base).evalInst (instructions[14]'(by decide)) s14 = s15 := by
      change (program base).evalInst _ s14 = s15
      simpa only [instructions, s15, s1, s2, s3, s4, s14, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using moveWideInstruction base s14 0 0
    have prefix14 {trace : List TraceEvent} (tail : Fetched (program base) s15 trace s16) :=
      prepend ⟨14, by decide⟩ (s := s14) e.image
      (by simpa only [s1, s2, s3, s4, s14, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s14, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step14 tail
    have step15 : (program base).evalInst (instructions[15]'(by decide)) s15 = s16 := by
      change (program base).evalInst _ s15 = s16
      simpa only [instructions, s16, s1, s2, s3, s4, s15, s14, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using returnInstruction base s15
    have prefix15 {trace : List TraceEvent} (tail : Fetched (program base) s16 trace s16) :=
      prepend ⟨15, by decide⟩ (s := s15) e.image
      (by simpa only [s1, s2, s3, s4, s15, s14, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s15, s14, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step15 tail
    have replay := prefix0 ( prefix1 ( prefix2 ( prefix3 ( prefix14 ( prefix15 (Fetched.done s16))))))
    simpa [s1, s2, s3, s4, s15, s16, s14, instructions, observe, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc, recoveryOffset, thresholdOffset, windowOffset] using replay
  · simp [referenceMemory, epoch, s1, s2, s3, s4, s15, s16, s14, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr]
  · simp [s1, s2, s3, s4, s15, s16, s14, NormalReturn, ambient, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, status, e.running]
    intro r h0 h3 h4
    simp [h0, h3, h4]
  · simp [expectedTrace, epoch]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 1024 in
set_option maxHeartbeats 6000000 in
theorem replayAboveFloor (base : Word) (s : State) (e : Entry base s)
    (epoch : newEpoch (before s) (sent s))
    (small : ¬ ((before s).window.toNat / 2 < minimumWindow)) :
    ∃ t, Fetched (program base) s (expectedTrace base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 16 := by
  have branch1 : ((before s).recovery.toNat < (sent s).toNat) := epoch
  let half := (before s).window >>> 1
  have halfNat : half.toNat = (before s).window.toNat / 2 := by
    simp [half, BitVec.toNat_ushiftRight]
    omega
  have branch2 : ¬ (((before s).window >>> 1).toNat < 2400) := by
    simpa [halfNat, minimumWindow] using small
  let recoveryMem := s.mem.write64 (conn s + recoveryOffset) (now s)
  let thresholdMem := recoveryMem.write64 (conn s + thresholdOffset) half
  have winRec := wordStable s.mem (conn s + recoveryOffset) (conn s + windowOffset) (now s)
    (fieldsApart (conn s) 0x8b8 0x8c8 (by decide) (by decide) (by decide))
  have thRec := wordStable s.mem (conn s + recoveryOffset) (conn s + thresholdOffset) (now s)
    (fieldsApart (conn s) 0x8c0 0x8c8 (by decide) (by decide) (by decide))
  have winTh := wordStable recoveryMem (conn s + thresholdOffset) (conn s + windowOffset) half
    (fieldsApart (conn s) 0x8b8 0x8c0 (by decide) (by decide) (by decide))
  have windowRead : recoveryMem.canRead (conn s + windowOffset) 8 = true :=
    winRec.1.trans e.readWindow
  have thresholdWrite : recoveryMem.canWrite (conn s + thresholdOffset) 8 = true :=
    thRec.2.1.trans e.writeThreshold
  have windowWrite : thresholdMem.canWrite (conn s + windowOffset) 8 = true :=
    winTh.2.1.trans (winRec.2.1.trans e.writeWindow)
  have windowUnchanged : recoveryMem.read64 (conn s + windowOffset) = (before s).window := winRec.2.2
  have imageR : HasImage base recoveryMem :=
    stableImage base _ _ _ e.image (offsetApart _ _ 0x8c8 (by decide) e.separateCode)
  have imageT : HasImage base thresholdMem :=
    stableImage base _ _ _ imageR (offsetApart _ _ 0x8c0 (by decide) e.separateCode)
  let s1 := (s.writeReg64 (.gpr 3) (sent s)).advancePC
  let s2 := (s1.writeReg64 (.gpr 4) (before s).recovery).advancePC
  let s3 := (s2.setPState (compareFlags (sent s) (before s).recovery)).advancePC
  let s4 := s3.advancePC
  let s5 := (s4.writeReg64 (.gpr 3) (now s)).advancePC
  let s6 := (s5.setMem recoveryMem).advancePC
  let s7 := (s6.writeReg64 (.gpr 3) (before s).window).advancePC
  let s8 := (s7.writeReg64 (.gpr 3) half).advancePC
  let s9 := (s8.setMem thresholdMem).advancePC
  let s10 := (s9.writeReg64 (.gpr 4) 2400).advancePC
  let s11 := (s10.setPState (compareFlags half 2400)).advancePC
  let s12 := s11.setPC (s11.pc + 8)
  let s13 := s12
  let s14 := (s13.setMem (thresholdMem.write64 (conn s + windowOffset) half)).advancePC
  let s15 := (s14.writeReg64 (.gpr 0) 0).advancePC
  let s16 := s15.setPC (s.readReg64 (.gpr 30))
  refine ⟨s16, ?_, ?_, ?_, ?_⟩
  · simp only [expectedTrace, epoch, if_pos, small, if_pos, if_neg, List.cons_append, List.nil_append]
    have step0 : (program base).evalInst (instructions[0]'(by decide)) s = s1 := by
      change (program base).evalInst _ s = s1
      have h := wordLoad base s 3 1 0 (by
        simpa only [instructions, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero] using e.readSent)
      simpa only [instructions, s1, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot, windowUnchanged, half] using h
    have prefix0 {trace : List TraceEvent} (tail : Fetched (program base) s1 trace s16) :=
      prepend ⟨0, by decide⟩ (s := s) e.image
      (by simpa only [State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step0 tail
    have step1 : (program base).evalInst (instructions[1]'(by decide)) s1 = s2 := by
      change (program base).evalInst _ s1 = s2
      have h := wordLoad base s1 4 0 recoveryOffset (by
        simpa only [instructions, s1, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero] using e.readRecovery)
      simpa only [instructions, s2, s1, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot, windowUnchanged, half] using h
    have prefix1 {trace : List TraceEvent} (tail : Fetched (program base) s2 trace s16) :=
      prepend ⟨1, by decide⟩ (s := s1) e.image
      (by simpa only [s1, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step1 tail
    have step2 : (program base).evalInst (instructions[2]'(by decide)) s2 = s3 := by
      change (program base).evalInst _ s2 = s3
      simpa only [instructions, s3, s1, s2, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, half] using compareInstruction base s2
    have prefix2 {trace : List TraceEvent} (tail : Fetched (program base) s3 trace s16) :=
      prepend ⟨2, by decide⟩ (s := s2) e.image
      (by simpa only [s1, s2, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step2 tail
    have step3 : (program base).evalInst (instructions[3]'(by decide)) s3 = s4 := by
      change (program base).evalInst _ s3 = s4
      have h := branchLS base s3 (sent s) (before s).recovery rfl
      simpa only [instructions, s4, branch1, if_pos, if_neg] using h
    have prefix3 {trace : List TraceEvent} (tail : Fetched (program base) s4 trace s16) :=
      prepend ⟨3, by decide⟩ (s := s3) e.image
      (by simpa only [s1, s2, s3, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step3 tail
    have step4 : (program base).evalInst (instructions[4]'(by decide)) s4 = s5 := by
      change (program base).evalInst _ s4 = s5
      have h := wordLoad base s4 3 2 0 (by
        simpa only [instructions, s1, s2, s3, s4, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero] using e.readNow)
      simpa only [instructions, s5, s1, s2, s3, s4, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot, windowUnchanged, half] using h
    have prefix4 {trace : List TraceEvent} (tail : Fetched (program base) s5 trace s16) :=
      prepend ⟨4, by decide⟩ (s := s4) e.image
      (by simpa only [s1, s2, s3, s4, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step4 tail
    have step5 : (program base).evalInst (instructions[5]'(by decide)) s5 = s6 := by
      change (program base).evalInst _ s5 = s6
      have h := wordStore base s5 3 0 recoveryOffset (by
        simpa only [instructions, s1, s2, s3, s4, s5, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero] using e.writeRecovery)
      simpa only [instructions, s6, s1, s2, s3, s4, s5, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot, windowUnchanged, half] using h
    have prefix5 {trace : List TraceEvent} (tail : Fetched (program base) s6 trace s16) :=
      prepend ⟨5, by decide⟩ (s := s5) e.image
      (by simpa only [s1, s2, s3, s4, s5, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step5 tail
    have step6 : (program base).evalInst (instructions[6]'(by decide)) s6 = s7 := by
      change (program base).evalInst _ s6 = s7
      have h := wordLoad base s6 3 0 windowOffset (by
        simpa only [instructions, s1, s2, s3, s4, s5, s6, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero] using windowRead)
      have location : s6.readReg64 (.gpr 0) = conn s := rfl
      have memory : s6.mem = recoveryMem := rfl
      change (program base).evalInst (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) windowOffset)) s6 = s7
      rw [h, location, memory, windowUnchanged]
    have prefix6 {trace : List TraceEvent} (tail : Fetched (program base) s7 trace s16) :=
      prepend ⟨6, by decide⟩ (s := s6) imageR
      (by simpa only [s1, s2, s3, s4, s5, s6, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step6 tail
    have step7 : (program base).evalInst (instructions[7]'(by decide)) s7 = s8 := by
      change (program base).evalInst _ s7 = s8
      simpa only [instructions, s8, s1, s2, s3, s4, s5, s6, s7, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, half] using shiftInstruction base s7
    have prefix7 {trace : List TraceEvent} (tail : Fetched (program base) s8 trace s16) :=
      prepend ⟨7, by decide⟩ (s := s7) imageR
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step7 tail
    have step8 : (program base).evalInst (instructions[8]'(by decide)) s8 = s9 := by
      change (program base).evalInst _ s8 = s9
      have h := wordStore base s8 3 0 thresholdOffset (by
        simpa only [instructions, s1, s2, s3, s4, s5, s6, s7, s8, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero] using thresholdWrite)
      simpa only [instructions, s9, s1, s2, s3, s4, s5, s6, s7, s8, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot, windowUnchanged, half] using h
    have prefix8 {trace : List TraceEvent} (tail : Fetched (program base) s9 trace s16) :=
      prepend ⟨8, by decide⟩ (s := s8) imageR
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step8 tail
    have step9 : (program base).evalInst (instructions[9]'(by decide)) s9 = s10 := by
      change (program base).evalInst _ s9 = s10
      simpa only [instructions, s10, s1, s2, s3, s4, s5, s6, s7, s8, s9, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, half] using moveWideInstruction base s9 4 2400
    have prefix9 {trace : List TraceEvent} (tail : Fetched (program base) s10 trace s16) :=
      prepend ⟨9, by decide⟩ (s := s9) imageT
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, s9, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step9 tail
    have step10 : (program base).evalInst (instructions[10]'(by decide)) s10 = s11 := by
      change (program base).evalInst _ s10 = s11
      simpa only [instructions, s11, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, half] using compareInstruction base s10
    have prefix10 {trace : List TraceEvent} (tail : Fetched (program base) s11 trace s16) :=
      prepend ⟨10, by decide⟩ (s := s10) imageT
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step10 tail
    have step11 : (program base).evalInst (instructions[11]'(by decide)) s11 = s12 := by
      change (program base).evalInst _ s11 = s12
      have h := branchCS base s11 half 2400 rfl
      have check : ¬ (half.toNat < (2400 : Word).toNat) := branch2
      change (program base).evalInst (.bCond .CS 8) s11 = s12
      rw [h, if_neg check]
    have prefix11 {trace : List TraceEvent} (tail : Fetched (program base) s12 trace s16) :=
      prepend ⟨11, by decide⟩ (s := s11) imageT
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step11 tail
    have step13 : (program base).evalInst (instructions[13]'(by decide)) s13 = s14 := by
      change (program base).evalInst _ s13 = s14
      have h := wordStore base s13 3 0 windowOffset (by
        simpa only [instructions, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero] using windowWrite)
      simpa only [instructions, s14, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot, windowUnchanged, half] using h
    have prefix13 {trace : List TraceEvent} (tail : Fetched (program base) s14 trace s16) :=
      prepend ⟨13, by decide⟩ (s := s13) imageT
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step13 tail
    have imageW : HasImage base s14.mem := by
      change HasImage base (thresholdMem.write64 (conn s + windowOffset) half)
      exact stableImage base (conn s + windowOffset) thresholdMem half imageT
        (offsetApart _ _ 0x8b8 (by decide) e.separateCode)
    have step14 : (program base).evalInst (instructions[14]'(by decide)) s14 = s15 := by
      change (program base).evalInst _ s14 = s15
      simpa only [instructions, s15, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s14, s13, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, half] using moveWideInstruction base s14 0 0
    have prefix14 {trace : List TraceEvent} (tail : Fetched (program base) s15 trace s16) :=
      prepend ⟨14, by decide⟩ (s := s14) imageW
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s14, s13, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s14, s13, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step14 tail
    have step15 : (program base).evalInst (instructions[15]'(by decide)) s15 = s16 := by
      change (program base).evalInst _ s15 = s16
      simpa only [instructions, s16, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s14, s15, s13, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, half] using returnInstruction base s15
    have prefix15 {trace : List TraceEvent} (tail : Fetched (program base) s16 trace s16) :=
      prepend ⟨15, by decide⟩ (s := s15) imageW
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s14, s15, s13, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s14, s15, s13, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step15 tail
    have replay := prefix0 ( prefix1 ( prefix2 ( prefix3 ( prefix4 ( prefix5 ( prefix6 ( prefix7 ( prefix8 ( prefix9 ( prefix10 ( prefix11 ( prefix13 ( prefix14 ( prefix15 (Fetched.done s16)))))))))))))))
    simpa [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s14, s15, s16, s13, instructions, observe, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc, recoveryOffset, thresholdOffset, windowOffset] using replay
  · change thresholdMem.write64 (conn s + windowOffset) half = referenceMemory s
    simp only [referenceMemory, epoch, if_pos, transition, halfWord, floorWord, branch2, if_neg]
    rfl
  · simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s14, s15, s16, s13, NormalReturn, ambient, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, status, e.running]
    intro r h0 h3 h4
    simp [h0, h3, h4]
  · simp [expectedTrace, epoch, small]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 1024 in
set_option maxHeartbeats 6000000 in
theorem replayBelowFloor (base : Word) (s : State) (e : Entry base s)
    (epoch : newEpoch (before s) (sent s))
    (small : ((before s).window.toNat / 2 < minimumWindow)) :
    ∃ t, Fetched (program base) s (expectedTrace base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 16 := by
  have branch1 : ((before s).recovery.toNat < (sent s).toNat) := epoch
  let half := (before s).window >>> 1
  have halfNat : half.toNat = (before s).window.toNat / 2 := by
    simp [half, BitVec.toNat_ushiftRight]
    omega
  have branch2 : (((before s).window >>> 1).toNat < 2400) := by
    simpa [halfNat, minimumWindow] using small
  let recoveryMem := s.mem.write64 (conn s + recoveryOffset) (now s)
  let thresholdMem := recoveryMem.write64 (conn s + thresholdOffset) half
  have winRec := wordStable s.mem (conn s + recoveryOffset) (conn s + windowOffset) (now s)
    (fieldsApart (conn s) 0x8b8 0x8c8 (by decide) (by decide) (by decide))
  have thRec := wordStable s.mem (conn s + recoveryOffset) (conn s + thresholdOffset) (now s)
    (fieldsApart (conn s) 0x8c0 0x8c8 (by decide) (by decide) (by decide))
  have winTh := wordStable recoveryMem (conn s + thresholdOffset) (conn s + windowOffset) half
    (fieldsApart (conn s) 0x8b8 0x8c0 (by decide) (by decide) (by decide))
  have windowRead : recoveryMem.canRead (conn s + windowOffset) 8 = true :=
    winRec.1.trans e.readWindow
  have thresholdWrite : recoveryMem.canWrite (conn s + thresholdOffset) 8 = true :=
    thRec.2.1.trans e.writeThreshold
  have windowWrite : thresholdMem.canWrite (conn s + windowOffset) 8 = true :=
    winTh.2.1.trans (winRec.2.1.trans e.writeWindow)
  have windowUnchanged : recoveryMem.read64 (conn s + windowOffset) = (before s).window := winRec.2.2
  have imageR : HasImage base recoveryMem :=
    stableImage base _ _ _ e.image (offsetApart _ _ 0x8c8 (by decide) e.separateCode)
  have imageT : HasImage base thresholdMem :=
    stableImage base _ _ _ imageR (offsetApart _ _ 0x8c0 (by decide) e.separateCode)
  let s1 := (s.writeReg64 (.gpr 3) (sent s)).advancePC
  let s2 := (s1.writeReg64 (.gpr 4) (before s).recovery).advancePC
  let s3 := (s2.setPState (compareFlags (sent s) (before s).recovery)).advancePC
  let s4 := s3.advancePC
  let s5 := (s4.writeReg64 (.gpr 3) (now s)).advancePC
  let s6 := (s5.setMem recoveryMem).advancePC
  let s7 := (s6.writeReg64 (.gpr 3) (before s).window).advancePC
  let s8 := (s7.writeReg64 (.gpr 3) half).advancePC
  let s9 := (s8.setMem thresholdMem).advancePC
  let s10 := (s9.writeReg64 (.gpr 4) 2400).advancePC
  let s11 := (s10.setPState (compareFlags half 2400)).advancePC
  let s12 := s11.advancePC
  let s13 := (s12.writeReg64 (.gpr 3) 2400).advancePC
  let s14 := (s13.setMem (thresholdMem.write64 (conn s + windowOffset) 2400)).advancePC
  let s15 := (s14.writeReg64 (.gpr 0) 0).advancePC
  let s16 := s15.setPC (s.readReg64 (.gpr 30))
  refine ⟨s16, ?_, ?_, ?_, ?_⟩
  · simp only [expectedTrace, epoch, if_pos, small, if_pos, if_neg, List.cons_append, List.nil_append]
    have step0 : (program base).evalInst (instructions[0]'(by decide)) s = s1 := by
      change (program base).evalInst _ s = s1
      have h := wordLoad base s 3 1 0 (by
        simpa only [instructions, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero] using e.readSent)
      simpa only [instructions, s1, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot, windowUnchanged, half] using h
    have prefix0 {trace : List TraceEvent} (tail : Fetched (program base) s1 trace s16) :=
      prepend ⟨0, by decide⟩ (s := s) e.image
      (by simpa only [State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step0 tail
    have step1 : (program base).evalInst (instructions[1]'(by decide)) s1 = s2 := by
      change (program base).evalInst _ s1 = s2
      have h := wordLoad base s1 4 0 recoveryOffset (by
        simpa only [instructions, s1, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero] using e.readRecovery)
      simpa only [instructions, s2, s1, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot, windowUnchanged, half] using h
    have prefix1 {trace : List TraceEvent} (tail : Fetched (program base) s2 trace s16) :=
      prepend ⟨1, by decide⟩ (s := s1) e.image
      (by simpa only [s1, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step1 tail
    have step2 : (program base).evalInst (instructions[2]'(by decide)) s2 = s3 := by
      change (program base).evalInst _ s2 = s3
      simpa only [instructions, s3, s1, s2, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, half] using compareInstruction base s2
    have prefix2 {trace : List TraceEvent} (tail : Fetched (program base) s3 trace s16) :=
      prepend ⟨2, by decide⟩ (s := s2) e.image
      (by simpa only [s1, s2, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step2 tail
    have step3 : (program base).evalInst (instructions[3]'(by decide)) s3 = s4 := by
      change (program base).evalInst _ s3 = s4
      have h := branchLS base s3 (sent s) (before s).recovery rfl
      simpa only [instructions, s4, branch1, if_pos, if_neg] using h
    have prefix3 {trace : List TraceEvent} (tail : Fetched (program base) s4 trace s16) :=
      prepend ⟨3, by decide⟩ (s := s3) e.image
      (by simpa only [s1, s2, s3, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step3 tail
    have step4 : (program base).evalInst (instructions[4]'(by decide)) s4 = s5 := by
      change (program base).evalInst _ s4 = s5
      have h := wordLoad base s4 3 2 0 (by
        simpa only [instructions, s1, s2, s3, s4, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero] using e.readNow)
      simpa only [instructions, s5, s1, s2, s3, s4, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot, windowUnchanged, half] using h
    have prefix4 {trace : List TraceEvent} (tail : Fetched (program base) s5 trace s16) :=
      prepend ⟨4, by decide⟩ (s := s4) e.image
      (by simpa only [s1, s2, s3, s4, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step4 tail
    have step5 : (program base).evalInst (instructions[5]'(by decide)) s5 = s6 := by
      change (program base).evalInst _ s5 = s6
      have h := wordStore base s5 3 0 recoveryOffset (by
        simpa only [instructions, s1, s2, s3, s4, s5, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero] using e.writeRecovery)
      simpa only [instructions, s6, s1, s2, s3, s4, s5, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot, windowUnchanged, half] using h
    have prefix5 {trace : List TraceEvent} (tail : Fetched (program base) s6 trace s16) :=
      prepend ⟨5, by decide⟩ (s := s5) e.image
      (by simpa only [s1, s2, s3, s4, s5, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step5 tail
    have step6 : (program base).evalInst (instructions[6]'(by decide)) s6 = s7 := by
      change (program base).evalInst _ s6 = s7
      have h := wordLoad base s6 3 0 windowOffset (by
        simpa only [instructions, s1, s2, s3, s4, s5, s6, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero] using windowRead)
      have location : s6.readReg64 (.gpr 0) = conn s := rfl
      have memory : s6.mem = recoveryMem := rfl
      change (program base).evalInst (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) windowOffset)) s6 = s7
      rw [h, location, memory, windowUnchanged]
    have prefix6 {trace : List TraceEvent} (tail : Fetched (program base) s7 trace s16) :=
      prepend ⟨6, by decide⟩ (s := s6) imageR
      (by simpa only [s1, s2, s3, s4, s5, s6, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step6 tail
    have step7 : (program base).evalInst (instructions[7]'(by decide)) s7 = s8 := by
      change (program base).evalInst _ s7 = s8
      simpa only [instructions, s8, s1, s2, s3, s4, s5, s6, s7, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, half] using shiftInstruction base s7
    have prefix7 {trace : List TraceEvent} (tail : Fetched (program base) s8 trace s16) :=
      prepend ⟨7, by decide⟩ (s := s7) imageR
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step7 tail
    have step8 : (program base).evalInst (instructions[8]'(by decide)) s8 = s9 := by
      change (program base).evalInst _ s8 = s9
      have h := wordStore base s8 3 0 thresholdOffset (by
        simpa only [instructions, s1, s2, s3, s4, s5, s6, s7, s8, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero] using thresholdWrite)
      simpa only [instructions, s9, s1, s2, s3, s4, s5, s6, s7, s8, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot, windowUnchanged, half] using h
    have prefix8 {trace : List TraceEvent} (tail : Fetched (program base) s9 trace s16) :=
      prepend ⟨8, by decide⟩ (s := s8) imageR
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step8 tail
    have step9 : (program base).evalInst (instructions[9]'(by decide)) s9 = s10 := by
      change (program base).evalInst _ s9 = s10
      simpa only [instructions, s10, s1, s2, s3, s4, s5, s6, s7, s8, s9, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, half] using moveWideInstruction base s9 4 2400
    have prefix9 {trace : List TraceEvent} (tail : Fetched (program base) s10 trace s16) :=
      prepend ⟨9, by decide⟩ (s := s9) imageT
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, s9, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step9 tail
    have step10 : (program base).evalInst (instructions[10]'(by decide)) s10 = s11 := by
      change (program base).evalInst _ s10 = s11
      simpa only [instructions, s11, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, half] using compareInstruction base s10
    have prefix10 {trace : List TraceEvent} (tail : Fetched (program base) s11 trace s16) :=
      prepend ⟨10, by decide⟩ (s := s10) imageT
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step10 tail
    have step11 : (program base).evalInst (instructions[11]'(by decide)) s11 = s12 := by
      change (program base).evalInst _ s11 = s12
      have h := branchCS base s11 half 2400 rfl
      have check : half.toNat < (2400 : Word).toNat := branch2
      change (program base).evalInst (.bCond .CS 8) s11 = s12
      rw [h, if_pos check]
    have prefix11 {trace : List TraceEvent} (tail : Fetched (program base) s12 trace s16) :=
      prepend ⟨11, by decide⟩ (s := s11) imageT
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step11 tail
    have step12 : (program base).evalInst (instructions[12]'(by decide)) s12 = s13 := by
      change (program base).evalInst _ s12 = s13
      simpa only [instructions, s13, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, half] using moveWideInstruction base s12 3 2400
    have prefix12 {trace : List TraceEvent} (tail : Fetched (program base) s13 trace s16) :=
      prepend ⟨12, by decide⟩ (s := s12) imageT
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step12 tail
    have step13 : (program base).evalInst (instructions[13]'(by decide)) s13 = s14 := by
      change (program base).evalInst _ s13 = s14
      have h := wordStore base s13 3 0 windowOffset (by
        simpa only [instructions, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero] using windowWrite)
      simpa only [instructions, s14, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, BitVec.add_zero, addZero, recoveryOffset, windowOffset, thresholdOffset, sent, now, before, snapshot, windowUnchanged, half] using h
    have prefix13 {trace : List TraceEvent} (tail : Fetched (program base) s14 trace s16) :=
      prepend ⟨13, by decide⟩ (s := s13) imageT
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step13 tail
    have imageW : HasImage base s14.mem := by
      change HasImage base (thresholdMem.write64 (conn s + windowOffset) 2400)
      exact stableImage base (conn s + windowOffset) thresholdMem 2400 imageT
        (offsetApart _ _ 0x8b8 (by decide) e.separateCode)
    have step14 : (program base).evalInst (instructions[14]'(by decide)) s14 = s15 := by
      change (program base).evalInst _ s14 = s15
      simpa only [instructions, s15, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, half] using moveWideInstruction base s14 0 0
    have prefix14 {trace : List TraceEvent} (tail : Fetched (program base) s15 trace s16) :=
      prepend ⟨14, by decide⟩ (s := s14) imageW
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step14 tail
    have step15 : (program base).evalInst (instructions[15]'(by decide)) s15 = s16 := by
      change (program base).evalInst _ s15 = s16
      simpa only [instructions, s16, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, half] using returnInstruction base s15
    have prefix15 {trace : List TraceEvent} (tail : Fetched (program base) s16 trace s16) :=
      prepend ⟨15, by decide⟩ (s := s15) imageW
      (by simpa only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr] using e.running)
      (by simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc]) step15 tail
    have replay := prefix0 ( prefix1 ( prefix2 ( prefix3 ( prefix4 ( prefix5 ( prefix6 ( prefix7 ( prefix8 ( prefix9 ( prefix10 ( prefix11 ( prefix12 ( prefix13 ( prefix14 ( prefix15 (Fetched.done s16))))))))))))))))
    simpa [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, instructions, observe, relativeAddress, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, e.pc, recoveryOffset, thresholdOffset, windowOffset] using replay
  · change thresholdMem.write64 (conn s + windowOffset) 2400 = referenceMemory s
    simp only [referenceMemory, epoch, if_pos, transition, halfWord, floorWord, branch2, if_neg]
    rfl
  · simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, NormalReturn, ambient, State.setPC, State.advancePC, State.setMem, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, conn, sentPtr, nowPtr, status, e.running]
    intro r h0 h3 h4
    simp [h0, h3, h4]
  · simp [expectedTrace, epoch, small]

theorem contract : Contract := by
  intro base s e
  by_cases epoch : newEpoch (before s) (sent s)
  · by_cases small : (before s).window.toNat / 2 < minimumWindow
    · exact replayBelowFloor base s e epoch small
    · exact replayAboveFloor base s e epoch small
  · exact replayNoReaction base s e epoch

theorem quic_cc_lost.equal : Expected := by
  constructor <;> exact contract

end Quic.CCLost.ARM64
