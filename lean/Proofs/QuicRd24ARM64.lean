import Requirements.QuicRd24ARM64

namespace Quic.Rd24.ARM64

open Arm64

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
set_option maxRecDepth 2048
set_option pp.maxSteps 180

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

theorem stableImage (base p : Word) (m : Memory) (value : Word) (loaded : HasImage base m)
    (apart : Apart base 56 p 8) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := relativeAddress base (4 * i.val)
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a relativeAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 14 := i.isLt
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


private theorem byteLoad (base : Word) (s : State) (d : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 0) + off) 1 = true) :
    (program base).evalInst (.ldr .W32 .B8 false (.gpr d) (.Offset (.gpr 0) off)) s =
      (s.writeReg64 (.gpr d) ((s.mem.read8 (s.readReg64 (.gpr 0) + off)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.regs.read 0#5 + off) 1 = true at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, allowed,
    State.readReg64, State.writeReg, State.writeReg64, State.advancePC]

private theorem compareImmediate (base : Word) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 3) 3 false) s =
      (s.setPState (compareFlags (s.readReg64 (.gpr 3)) 3)).advancePC := by
  rfl

private theorem branchShort (base : Word) (s : State) (n : Word)
    (flags : s.pstate = compareFlags n 3) :
    (program base).evalInst (.bCond .CC 40) s =
      if sufficient n then s.advancePC else s.setPC (s.pc + 40) := by
  by_cases h : sufficient n <;>
    simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry,
      h, Nat.lt_of_not_ge, Nat.not_lt_of_ge]

private theorem bytes_combine (a b c : BitVec 8) :
    ((a.zeroExtend 32 <<< 16) ||| (b.zeroExtend 32 <<< 8) ||| c.zeroExtend 32) =
      ((a ++ b) ++ c).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
      BitVec.getElem_append, BitVec.append_def]
  all_goals change _ = ((a ++ b) ++ c)[_]
  all_goals rw [BitVec.getElem_append] <;> simp [BitVec.getElem_append]
  all_goals change _ = (a ++ b)[_]
  all_goals rw [BitVec.getElem_append] <;> simp

private theorem append_value (a b c : BitVec 8) : ((a ++ b) ++ c).zeroExtend 64 =
    BitVec.ofNat 64 (65536 * a.toNat + 256 * b.toNat + c.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 24 ≤ 64), BitVec.toNat_ofNat]
  change ((a ++ b) ++ c).toNat = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt c.isLt,
    BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt]
  simp only [Nat.shiftLeft_eq, Nat.reducePow]
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  omega

private theorem packed_reference (a b c : BitVec 8) :
    (((a.zeroExtend 32 <<< 16) ||| (b.zeroExtend 32 <<< 8) ||| c.zeroExtend 32).zeroExtend 64) =
      BitVec.ofNat 64 (Quic.Get24.reference (UInt8.ofBitVec a) (UInt8.ofBitVec b) (UInt8.ofBitVec c)) := by
  rw [bytes_combine, Quic.Get24.reference_eq]
  simpa using append_value a b c

private theorem fetchedAt {base : Word} {s t u : State} {trace : List Quic.Rd24.TraceEvent}
    {event : Quic.Rd24.TraceEvent} (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base (4 * i.val))
    (seen : observe s (instructions[i.val]'(by exact i.isLt)) = event)
    (next : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t)
    (tail : Fetched (program base) t trace u) :
    Fetched (program base) s (event :: trace) u := by
  rw [← seen]
  apply Fetched.next running
  · rw [pc]
    exact fetchInstruction loaded i
  · rw [next]
    exact tail

private theorem replay (base : Word) (s : State) (e : Entry base s) :
    ∃ t, Fetched (program base) s (expectedTrace base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (expectedTrace base s).length ≤ 12 := by
  let s1 := (s.writeReg64 (.gpr 3) (available s)).advancePC
  let s2 := (s1.setPState (compareFlags (available s) 3)).advancePC
  have h0 : (program base).evalInst instructions[0] s = s1 := by
    simpa [s1, instructions, available] using wordLoad base s 3 1 0 (by simpa [availablePtr] using e.readCount)
  have h1 : (program base).evalInst instructions[1] s1 = s2 := by
    rw [show instructions[1] = .addSubImm .W64 .SUBS .xzr (.gpr 3) 3 false from rfl, compareImmediate]
    simp [s1, s2, State.setPState, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have br := branchShort base s2 (available s) rfl
  by_cases enough : sufficient (available s)
  · let a := s.mem.read8 (input s)
    let b := s.mem.read8 (input s + 1)
    let c := s.mem.read8 (input s + 2)
    let high : BitVec 32 := a.zeroExtend 32 <<< 16
    let middle : BitVec 32 := high ||| (b.zeroExtend 32 <<< 8)
    let value : Word := (middle ||| c.zeroExtend 32).zeroExtend 64
    let s3 := s2.advancePC
    let s4 := (s3.writeReg64 (.gpr 3) (a.zeroExtend 64)).advancePC
    let s5 := (s4.writeReg64 (.gpr 4) (b.zeroExtend 64)).advancePC
    let s6 := (s5.writeReg64 (.gpr 5) (c.zeroExtend 64)).advancePC
    let s7 := (s6.writeReg64 (.gpr 3) (high.zeroExtend 64)).advancePC
    let s8 := (s7.writeReg64 (.gpr 3) (middle.zeroExtend 64)).advancePC
    let s9 := (s8.writeReg64 (.gpr 3) value).advancePC
    let s10 := (s9.setMem (s.mem.write64 (output s) value)).advancePC
    let s11 := (s10.writeReg64 (.gpr 0) 0).advancePC
    let result := s11.setPC (s.readReg64 (.gpr 30))
    have h2 : (program base).evalInst instructions[2] s2 = s3 := by
      simpa [instructions, enough, s3] using br
    have read0 := e.readInput enough 0 (by decide)
    have read1 := e.readInput enough 1 (by decide)
    have read2 := e.readInput enough 2 (by decide)
    have h3 : (program base).evalInst instructions[3] s3 = s4 := by
      have h := byteLoad base s3 3 0
      have good := h (by simpa [s3, s2, s1, input, relativeAddress, State.readReg64, State.writeReg64,
        State.setPState, State.advancePC, RegFile.read, RegFile.write] using read0)
      simpa [instructions, s4, s3, s2, s1, State.setPState, State.readReg64, State.writeReg64,
        State.writeReg, State.advancePC, RegFile.read, RegFile.write, input, a, b, c] using good
    have h4 : (program base).evalInst instructions[4] s4 = s5 := by
      have h := byteLoad base s4 4 1
      have good := h (by simpa [s4, s3, s2, s1, input, relativeAddress, State.readReg64, State.writeReg64,
        State.setPState, State.advancePC, RegFile.read, RegFile.write] using read1)
      simpa [instructions, s5, s4, s3, s2, s1, State.setPState, State.readReg64, State.writeReg64,
        State.writeReg, State.advancePC, RegFile.read, RegFile.write, input, a, b, c] using good
    have h5 : (program base).evalInst instructions[5] s5 = s6 := by
      have h := byteLoad base s5 5 2
      have good := h (by simpa [s5, s4, s3, s2, s1, input, relativeAddress, State.readReg64, State.writeReg64,
        State.setPState, State.advancePC, RegFile.read, RegFile.write] using read2)
      simpa [instructions, s6, s5, s4, s3, s2, s1, State.setPState, State.readReg64, State.writeReg64,
        State.writeReg, State.advancePC, RegFile.read, RegFile.write, input, a, b, c] using good
    have h6 : (program base).evalInst instructions[6] s6 = s7 := by
      simp [instructions, Program.evalInst, execInstWithSvc, evalBitfield, s7, s6, s5, s4, high,
        State.readReg, State.readReg32, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
        show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide]
    have h7 : (program base).evalInst instructions[7] s7 = s8 := by
      simp [instructions, Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift32, s8, s7, s6, s5, middle,
        State.readReg, State.readReg32, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
        show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide]
    have h8 : (program base).evalInst instructions[8] s8 = s9 := by
      simp [instructions, Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift32, s9, s8, s7, s6, value,
        State.readReg, State.readReg32, State.readReg64, State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
        show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide]
    have h9 : (program base).evalInst instructions[9] s9 = s10 := by
      rw [show instructions[9] = .str .X64 (.gpr 3) (.Offset (.gpr 2) 0) from rfl, wordStore]
      · simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, output, State.readReg64, State.writeReg64,
          State.setPState, State.advancePC, RegFile.read, RegFile.write]
      · simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1, output, State.readReg64, State.writeReg64,
          State.setPState, State.advancePC, RegFile.read, RegFile.write] using e.writeOutput
    have h10 : (program base).evalInst instructions[10] s10 = s11 := rfl
    have h11 : (program base).evalInst instructions[11] s11 = result := rfl
    have imageOut := stableImage base (output s) s.mem value e.image
      (fun i hi j hj eq => e.separateCode j hj i hi eq.symm)
    refine ⟨result, ?_, ?_, ?_, by simp [expectedTrace, enough]⟩
    · simp only [expectedTrace, enough, if_true, List.cons_append, List.nil_append]
      refine fetchedAt ⟨0, by decide⟩ e.image e.running ?_ ?_ h0 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPState]
      refine fetchedAt ⟨1, by decide⟩ e.image e.running ?_ ?_ h1 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, s1, State.setPState]
      refine fetchedAt ⟨2, by decide⟩ e.image e.running ?_ ?_ h2 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, s2, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, s2, s1, State.setPState]
      refine fetchedAt ⟨3, by decide⟩ e.image e.running ?_ ?_ h3 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, s3, s2, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, s3, s2, s1, State.setPState]
      refine fetchedAt ⟨4, by decide⟩ e.image e.running ?_ ?_ h4 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, s4, s3, s2, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, s4, s3, s2, s1, State.setPState]
      refine fetchedAt ⟨5, by decide⟩ e.image e.running ?_ ?_ h5 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, s5, s4, s3, s2, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, s5, s4, s3, s2, s1, State.setPState]
      refine fetchedAt ⟨6, by decide⟩ e.image e.running ?_ ?_ h6 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, s6, s5, s4, s3, s2, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, s6, s5, s4, s3, s2, s1, State.setPState]
      refine fetchedAt ⟨7, by decide⟩ e.image e.running ?_ ?_ h7 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, s7, s6, s5, s4, s3, s2, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, s7, s6, s5, s4, s3, s2, s1, State.setPState]
      refine fetchedAt ⟨8, by decide⟩ e.image e.running ?_ ?_ h8 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, s8, s7, s6, s5, s4, s3, s2, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, s8, s7, s6, s5, s4, s3, s2, s1, State.setPState]
      refine fetchedAt ⟨9, by decide⟩ e.image e.running ?_ ?_ h9 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.setPState]
      refine fetchedAt ⟨10, by decide⟩ imageOut e.running ?_ ?_ h10 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.setPState]
      refine fetchedAt ⟨11, by decide⟩ imageOut e.running ?_ ?_ h11 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, State.setPState]
      exact .done _
    · have same := packed_reference a b c
      simpa [result, s11, s10, referenceMemory, writeReference, decodeField, reference, enough, value, middle, high, a, b, c] using
        congrArg (s.mem.write64 (output s)) same
    · simp [NormalReturn, result, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, ambient,
        input, statusWord, reference, status, enough, e.running, State.setPC, State.setPState, State.setMem, State.advancePC,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
      intro r h0 h3 h4 h5
      simp [h0, h3, h4, h5]
  · let short := s2.setPC (s2.pc + 40)
    let finish := (short.writeReg64 (.gpr 0) 2).advancePC
    let result := finish.setPC (s.readReg64 (.gpr 30))
    have h2 : (program base).evalInst instructions[2] s2 = short := by
      simpa [instructions, enough, short] using br
    have h12 : (program base).evalInst instructions[12] short = finish := rfl
    have h13 : (program base).evalInst instructions[13] finish = result := rfl
    refine ⟨result, ?_, ?_, ?_, by simp [expectedTrace, enough]⟩
    · simp only [expectedTrace, enough, if_false, List.cons_append, List.nil_append]
      refine fetchedAt ⟨0, by decide⟩ e.image e.running ?_ ?_ h0 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPState]
      refine fetchedAt ⟨1, by decide⟩ e.image e.running ?_ ?_ h1 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, s1, State.setPState]
      refine fetchedAt ⟨2, by decide⟩ e.image e.running ?_ ?_ h2 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, s2, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, s2, s1, State.setPState]
      refine fetchedAt ⟨12, by decide⟩ e.image e.running ?_ ?_ h12 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, short, s2, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, short, s2, s1, State.setPState]
      refine fetchedAt ⟨13, by decide⟩ e.image e.running ?_ ?_ h13 ?_
      · simp [relativeAddress, e.pc, BitVec.add_assoc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, finish, short, s2, s1, State.setPState]
      · simp [observe, instructions, relativeAddress, e.pc, BitVec.add_assoc, input, availablePtr, output,
          State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, finish, short, s2, s1, State.setPState]
      exact .done _
    · simp [result, finish, short, s2, s1, referenceMemory, writeReference, decodeField, reference, enough, State.writeReg64, State.writeReg, State.setPState, State.advancePC, State.setPC]
    · simp [NormalReturn, result, finish, short, s2, s1, ambient, input, statusWord, reference, status, enough, e.running,
        State.setPC, State.setPState, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
      intro r h0 h3 h4 h5
      simp [h0, h3, h4, h5]

theorem quic_rd24.equal : Expected := by
  exact ⟨replay, replay, replay, replay, replay, replay, replay, replay, replay, replay,
    replay, replay, replay, replay, replay, replay, replay, replay, replay, replay, replay,
    replay, replay, replay, replay, replay, replay, replay, replay⟩

end Quic.Rd24.ARM64

#print axioms Quic.Rd24.ARM64.quic_rd24.equal
