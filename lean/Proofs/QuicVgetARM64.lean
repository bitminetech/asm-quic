import Requirements.QuicVgetARM64
import Proofs.QuicVgetReference

namespace Quic.Vget.ARM64
open Arm64

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 1) 0),
   .cbz .W64 false (.gpr 5) 76,
   .ldr .W32 .B8 false (.gpr 3) (.Offset (.gpr 0) 0),
   .bitfield .W64 .UBFM (.gpr 6) (.gpr 3) 6 63,
   .moveWide .W64 .MOVZ (.gpr 4) 1 0,
   .dataProc2 .W64 .LSLV (.gpr 4) (.gpr 4) (.gpr 6),
   .addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 4) .LSL 0,
   .bCond .CC 52,
   .str .X64 (.gpr 4) (.Offset (.gpr 2) 0),
   .logicalImm .W64 .AND (.gpr 6) (.gpr 3) 63,
   .moveWide .W64 .MOVZ (.gpr 7) 1 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 4) .LSL 0,
   .bCond .CS 20,
   .ldr .W32 .B8 false (.gpr 3) (.RegOffset (.gpr 0) (.gpr 7) .UXTX 0),
   .logicalShift .W64 .ORR (.gpr 6) (.gpr 3) (.gpr 6) .LSL 8,
   .addSubImm .W64 .ADD (.gpr 7) (.gpr 7) 1 false,
   .b (-20),
   .str .X64 (.gpr 6) (.Offset (.gpr 2) 8),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30),
   .moveWide .W64 .MOVZ (.gpr 0) 2 0,
   .ret (.gpr 30)]

theorem image_decodes : words.map decode = instructions.map some := by decide +kernel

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
  simp only [program, Program.fetchMem, relativeAddress, aligned, executable, word, decodes, Bool.not_true]
  rfl

theorem stableImage (base p : Word) (m : Memory) (value : Word) (loaded : HasImage base m)
    (apart : Apart base imageBytes.length p 8) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := relativeAddress base (4 * i.val)
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a relativeAddress
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 22 := i.isLt
    exact apart (4 * i.val + j) (by change 4 * i.val + j < 88; omega) k hk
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

private theorem fetchedAt {base : Word} {s t u : State} {trace : List Quic.Vget.TraceEvent}
    {event : Quic.Vget.TraceEvent} (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = relativeAddress base (4 * i.val))
    (seen : observeStep s (instructions[i.val]'(by exact i.isLt)) = event)
    (next : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t)
    (tail : Fetched (program base) t trace u) :
    Fetched (program base) s (event :: trace) u := by
  rw [← seen]
  apply Fetched.next running
  · rw [pc]
    exact fetchInstruction loaded i
  · rw [next]
    exact tail

private theorem empty (base : Word) (s : State) (e : Entry base s) (zero : available s = 0#64) :
    ∃ t, Fetched (program base) s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ (expectedTrace base s).length ≤ expectedSteps := by
  let s1 := (s.writeReg64 (.gpr 5) 0).advancePC
  let s2 := s1.setPC (relativeAddress base 80)
  let s3 := (s2.writeReg64 (.gpr 0) 2).advancePC
  let finish := s3.setPC (s.readReg64 (.gpr 30))
  have h0 : (program base).evalInst instructions[0] s = s1 := by
    have z : s.mem.read64 (s.readReg64 (.gpr 1)) = 0#64 := zero
    rw [show instructions[0] = .ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 1) 0) from rfl,
      wordLoad base s 5 1 0 (by simpa [availablePtr] using e.readCount)]
    change (s.writeReg64 (.gpr 5) (s.mem.read64 (s.readReg64 (.gpr 1) + 0#64))).advancePC = s1
    rw [BitVec.add_zero, z]
    rfl
  have h1 : (program base).evalInst instructions[1] s1 = s2 := by
    simp [s1, s2, instructions, Program.evalInst, execInstWithSvc, State.setPC,
      State.advancePC, State.readReg, State.readReg64, State.writeReg64, State.writeReg,
      RegFile.read, RegFile.write, e.pc, relativeAddress, BitVec.add_assoc]
  have h2 : (program base).evalInst instructions[20] s2 = s3 := rfl
  have h3 : (program base).evalInst instructions[21] s3 = finish := rfl
  refine ⟨finish, ?_, ?_, ?_, ?_⟩
  · simp only [expectedTrace, path, zero, if_true, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    refine fetchedAt ⟨0, by decide⟩ e.image e.running ?_ ?_ h0 ?_
    · simp [relativeAddress, e.pc]
    · simp [observeStep, instructions, relativeAddress, availablePtr, e.pc,
        evalAddrMode, checkRegSPAligned, AddrMode.baseReg]
    refine fetchedAt ⟨1, by decide⟩ e.image e.running ?_ ?_ h1 ?_
    · simp [s1, relativeAddress, e.pc, State.advancePC, State.writeReg64, State.writeReg]
    · simp [s1, observeStep, instructions, relativeAddress, e.pc,
        State.advancePC, State.writeReg64, State.writeReg]
    refine fetchedAt ⟨20, by decide⟩ e.image e.running rfl rfl h2 ?_
    refine fetchedAt ⟨21, by decide⟩ e.image e.running ?_ ?_ h3 (.done _)
    · simp [s3, s2, relativeAddress, State.setPC, State.advancePC, State.writeReg64,
        State.writeReg, BitVec.add_assoc]
    · simp [s3, s2, observeStep, instructions, relativeAddress, State.setPC,
        State.advancePC, State.writeReg64, State.writeReg, BitVec.add_assoc]
  · simp [referenceMemory, zero, writeReference, reference, wireBytes,
      EthLib.Networking.Quic.Varint.decodeList]
    rfl
  · refine ⟨rfl, e.running, rfl, ?_, ?_⟩
    · simp [zero, statusWord, reference, wireBytes, EthLib.Networking.Quic.Varint.decodeList]
      rfl
    · intro i h0 _ _ h5 _ _
      change i ≠ 0#5 at h0
      change i ≠ 5#5 at h5
      simp [finish, s3, s2, s1, State.setPC, State.advancePC, State.writeReg64,
        State.writeReg, State.readReg64, RegFile.read, RegFile.write, h0, h5]
  · simp [expectedTrace, path, zero, expectedSteps]

private theorem selectWidth (b : BitVec 8) :
    (1#64 <<< (((b.zeroExtend 64 : Word) >>> (6 : Nat)).toNat % 64)) =
      BitVec.ofNat 64 (tagWidth b) := by
  have small := b.isLt
  have div : b.toNat / 64 < 64 := by omega
  have toNat : (b.zeroExtend 64 : Word).toNat = b.toNat :=
    BitVec.toNat_setWidth_of_le (by decide)
  rw [BitVec.toNat_ushiftRight, toNat]
  rw [Nat.shiftRight_eq_div_pow]
  change (1#64 <<< (b.toNat / 64 % 64)) = _
  rw [Nat.mod_eq_of_lt div]
  apply BitVec.eq_of_toNat_eq
  simp [tagWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem readCountStep (base : Word) (s : State) (e : Entry base s) :
    (program base).evalInst instructions[0] s = (s.writeReg64 (.gpr 5) (available s)).advancePC := by
  rw [show instructions[0] = .ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 1) 0) from rfl,
    wordLoad base s 5 1 0 (by simpa [availablePtr] using e.readCount)]
  change (s.writeReg64 (.gpr 5) (s.mem.read64 (s.readReg64 (.gpr 1) + 0#64))).advancePC = _
  rw [BitVec.add_zero]
  rfl

private theorem stepCompare (base : Word) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shift64, evalAddSub, State.writeReg, State.writeReg64,
    RegFile.write, compareFlags, shiftVal, State.readReg]

private def widthState (s : State) : State :=
  let b := s.mem.read8 (input s)
  let v := b.zeroExtend 64
  let tag := v >>> (6 : Nat)
  let w := BitVec.ofNat 64 (tagWidth b)
  ((((s.writeReg64 (.gpr 5) (available s)).writeReg64 (.gpr 3) v).writeReg64 (.gpr 6) tag
    ).writeReg64 (.gpr 4) w).setPC (relativeAddress s.pc 24)

private def prefixTrace (base input count : Word) : List TraceEvent :=
  [(base, some (count, 8), none), (relativeAddress base 4, none, none),
   (relativeAddress base 8, some (input, 1), none),
   (relativeAddress base 12, none, none), (relativeAddress base 16, none, none),
   (relativeAddress base 20, none, none)]

private theorem nonemptyPrefix (base : Word) (s : State) (e : Entry base s)
    (nonzero : available s ≠ 0#64) {t trace}
    (suffix : Fetched (program base) (widthState s) trace t) :
    Fetched (program base) s (prefixTrace base (input s) (availablePtr s) ++ trace) t := by
  let v := (s.mem.read8 (input s)).zeroExtend 64
  let s1 := (s.writeReg64 (.gpr 5) (available s)).advancePC
  let s2 := s1.advancePC
  let s3 := (s2.writeReg64 (.gpr 3) v).advancePC
  let s4 := (s3.writeReg64 (.gpr 6) (v >>> (6 : Nat))).advancePC
  let s5 := (s4.writeReg64 (.gpr 4) 1).advancePC
  have h1 : (program base).evalInst instructions[1] s1 = s2 := by
    simp [instructions, Program.evalInst, execInstWithSvc, s1, s2, State.readReg, State.readReg64,
      State.writeReg64, State.writeReg, State.advancePC, RegFile.read, RegFile.write, nonzero]
  have pos : 0 < min (available s).toNat 8 := by
    have hnat : (available s).toNat ≠ 0 := fun h => nonzero (BitVec.eq_of_toNat_eq h)
    omega
  have h2 : (program base).evalInst instructions[2] s2 = s3 := by
    have p := e.readInput 0 pos
    rw [show instructions[2] = .ldr .W32 .B8 false (.gpr 3) (.Offset (.gpr 0) 0) from rfl,
      byteLoad]
    · simp [v, s3, s2, s1, input, State.readReg64, State.advancePC, State.writeReg64,
        State.writeReg, RegFile.read, RegFile.write]
    · simpa [s2, s1, input, relativeAddress, State.readReg64, State.advancePC, State.writeReg64,
        State.writeReg, RegFile.read, RegFile.write] using p
  have h3 : (program base).evalInst instructions[3] s3 = s4 := by
    simp [instructions, Program.evalInst, execInstWithSvc, evalBitfield, s3, s4, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, State.advancePC,
      show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide]
  have h4 : (program base).evalInst instructions[4] s4 = s5 := rfl
  have h5 : (program base).evalInst instructions[5] s5 = widthState s := by
    have select := selectWidth (s.mem.read8 (input s))
    have narrow : (s.mem.read8 (input s)).toNat % 2^64 = (s.mem.read8 (input s)).toNat :=
      Nat.mod_eq_of_lt (by have := (s.mem.read8 (input s)).isLt; omega)
    have tag : 1#64 <<< (((s.mem.read8 (input s)).toNat >>> 6) % 64) =
        BitVec.ofNat 64 (tagWidth (s.mem.read8 (input s))) := by
      simpa [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, narrow] using select
    simp [instructions, Program.evalInst, execInstWithSvc, shift64, s5, s4, s3, s2, s1,
      widthState, v, State.readReg, State.readReg64, State.writeReg64, State.writeReg,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc, relativeAddress,
      narrow, tag]
    funext i
    split <;> rfl
  unfold prefixTrace
  simp only [List.cons_append, List.nil_append]
  refine fetchedAt ⟨0, by decide⟩ e.image e.running ?_ ?_ (readCountStep base s e) ?_
  · simp [relativeAddress, e.pc]
  · simp [observeStep, instructions, relativeAddress, availablePtr, e.pc,
      evalAddrMode, checkRegSPAligned, AddrMode.baseReg]
  refine fetchedAt ⟨1, by decide⟩ e.image e.running ?_ ?_ h1 ?_
  · simp [s1, e.pc, relativeAddress, State.advancePC, State.writeReg64, State.writeReg]
  · simp [s1, observeStep, instructions, e.pc, relativeAddress, State.advancePC,
      State.writeReg64, State.writeReg]
  refine fetchedAt ⟨2, by decide⟩ e.image e.running ?_ ?_ h2 ?_
  · simp [s2, s1, e.pc, relativeAddress, State.advancePC, State.writeReg64,
      State.writeReg, BitVec.add_assoc]
  · simp [s2, s1, observeStep, instructions, e.pc, relativeAddress, input, State.advancePC,
      State.writeReg64, State.writeReg, State.readReg64, RegFile.read, RegFile.write,
      evalAddrMode, MemWidth.bytes, BitVec.add_assoc]
  refine fetchedAt ⟨3, by decide⟩ e.image e.running ?_ ?_ h3 ?_
  · simp [s3, s2, s1, e.pc, relativeAddress, State.advancePC, State.writeReg64,
      State.writeReg, BitVec.add_assoc]
  · simp [s3, s2, s1, observeStep, instructions, e.pc, relativeAddress, State.advancePC,
      State.writeReg64, State.writeReg, BitVec.add_assoc]
  refine fetchedAt ⟨4, by decide⟩ e.image e.running ?_ ?_ h4 ?_
  · simp [s4, s3, s2, s1, e.pc, relativeAddress, State.advancePC, State.writeReg64,
      State.writeReg, BitVec.add_assoc]
  · simp [s4, s3, s2, s1, observeStep, instructions, e.pc, relativeAddress, State.advancePC,
      State.writeReg64, State.writeReg, BitVec.add_assoc]
  refine fetchedAt ⟨5, by decide⟩ e.image e.running ?_ ?_ h5 suffix
  · simp [s5, s4, s3, s2, s1, e.pc, relativeAddress, State.advancePC, State.writeReg64,
      State.writeReg, BitVec.add_assoc]
  · simp [s5, s4, s3, s2, s1, observeStep, instructions, e.pc, relativeAddress,
      State.advancePC, State.writeReg64, State.writeReg, BitVec.add_assoc]

private theorem selectedWidth_eq (s : State) (nonzero : available s ≠ 0#64) :
    selectedWidth s = tagWidth (s.mem.read8 (input s)) := by
  unfold selectedWidth width tagWidth
  exact if_neg nonzero

private theorem widthWord_nat (b : BitVec 8) :
    (BitVec.ofNat 64 (tagWidth b)).toNat = tagWidth b := by
  exact Nat.mod_eq_of_lt (by have := (width_bounds b).2; omega)

private def afterCapacity (s : State) : State :=
  let ws := widthState s
  (ws.setPState (compareFlags (available s) (BitVec.ofNat 64 (tagWidth (s.mem.read8 (input s)))))).advancePC

private theorem afterCapacityExec (base : Word) (s : State) :
    (program base).evalInst instructions[6] (widthState s) = afterCapacity s := by
  simp [instructions, stepCompare, afterCapacity, widthState,
    State.readReg64, State.writeReg64, State.writeReg, State.setPC, RegFile.read, RegFile.write]

private theorem capacityCarry (s : State) :
    (afterCapacity s).pstate.c =
      decide (tagWidth (s.mem.read8 (input s)) ≤ (available s).toNat) := by
  change (compareFlags (available s) (BitVec.ofNat 64 (tagWidth (s.mem.read8 (input s))))).c = _
  rw [compareCarry, widthWord_nat]

private theorem capacityBranch (base : Word) (s : State) :
    (program base).evalInst instructions[7] (afterCapacity s) =
      if tagWidth (s.mem.read8 (input s)) ≤ (available s).toNat then
        (afterCapacity s).advancePC
      else
        (afterCapacity s).setPC (relativeAddress s.pc 80) := by
  have hw : tagWidth (s.mem.read8 (input s)) < 2^64 := by
    have := (width_bounds (s.mem.read8 (input s))).2
    omega
  by_cases h : tagWidth (s.mem.read8 (input s)) ≤ (available s).toNat <;>
    simp [instructions, Program.evalInst, execInstWithSvc, ConditionHolds, capacityCarry, h,
      afterCapacity, widthState, relativeAddress, BitVec.add_assoc, State.advancePC, State.setPC,
      State.writeReg64, State.writeReg, State.setPState, compareCarry, widthWord_nat, Nat.mod_eq_of_lt hw]

private theorem capacityPrefix (base : Word) (s : State) (e : Entry base s)
    (nonzero : available s ≠ 0#64) {t trace}
    (suffix : Fetched (program base)
      (if tagWidth (s.mem.read8 (input s)) ≤ (available s).toNat then
        (afterCapacity s).advancePC
       else (afterCapacity s).setPC (relativeAddress s.pc 80)) trace t) :
    Fetched (program base) s
      (prefixTrace base (input s) (availablePtr s) ++
        (relativeAddress base 24, none, none) :: (relativeAddress base 28, none, none) :: trace) t := by
  apply nonemptyPrefix base s e nonzero
  refine fetchedAt ⟨6, by decide⟩ e.image e.running ?_ ?_ (afterCapacityExec base s) ?_
  · simp [widthState, State.setPC, State.writeReg64, State.writeReg, e.pc]
  · simp [observeStep, instructions, widthState, State.setPC, State.writeReg64, State.writeReg, e.pc]
  refine fetchedAt ⟨7, by decide⟩ e.image e.running ?_ ?_ (capacityBranch base s) suffix
  · simp [afterCapacity, widthState, relativeAddress, State.setPC, State.setPState, State.advancePC,
      State.writeReg64, State.writeReg, e.pc, BitVec.add_assoc]
  · simp [observeStep, instructions, afterCapacity, widthState, relativeAddress,
      State.setPC, State.setPState, State.advancePC, State.writeReg64, State.writeReg, e.pc,
      BitVec.add_assoc]

private theorem truncated (base : Word) (s : State) (e : Entry base s)
    (nonzero : available s ≠ 0#64) (short : (available s).toNat < tagWidth (s.mem.read8 (input s))) :
    ∃ t, Fetched (program base) s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ (expectedTrace base s).length ≤ expectedSteps := by
  let pre := (afterCapacity s).setPC (relativeAddress s.pc 80)
  let retval := (pre.writeReg64 (.gpr 0) 2).advancePC
  let final := retval.setPC (s.readReg64 (.gpr 30))
  have hret : (program base).evalInst instructions[21] retval = final := rfl
  have nofit := Nat.not_le_of_lt short
  have decoded := reference_cases (available s) s.mem.read8 (input s) s.mem
    (fun w v => (s.mem.write64 (output s) w).write64 (relativeAddress (output s) 8) v)
  change (statusWord (available s) s.mem.read8 (input s) = _) ∧ referenceMemory s = _ at decoded
  change (statusWord (available s) s.mem.read8 (input s) =
      if available s ≠ 0#64 ∧ selectedWidth s ≤ (available s).toNat then 0 else 2) ∧ _ at decoded
  have fitNeg : ¬ (available s ≠ 0 ∧ width (available s) s.mem.read8 (input s) ≤ (available s).toNat) := by
    intro h
    exact nofit (by simpa only [← selectedWidth_eq s nonzero] using h.2)
  rw [if_neg fitNeg] at decoded
  simp only [selectedWidth_eq s nonzero, nofit, and_false, if_false] at decoded
  have pathShape : expectedTrace base s =
      prefixTrace base (input s) (availablePtr s) ++
        [(relativeAddress base 24, none, none), (relativeAddress base 28, none, none),
         (relativeAddress base 80, none, none), (relativeAddress base 84, none, none)] := by
    simp [expectedTrace, path, nonzero, selectedWidth_eq s nonzero, nofit, prefixTrace, relativeAddress]
  refine ⟨final, ?_, ?_, ?_, by simp [pathShape, prefixTrace, expectedSteps]⟩
  · rw [pathShape]
    apply capacityPrefix base s e nonzero
    rw [if_neg nofit]
    refine fetchedAt ⟨20, by decide⟩ e.image e.running ?_ ?_
      (show (program base).evalInst instructions[20] pre = retval from rfl) ?_
    · simp [pre, State.setPC, e.pc]
    · simp [pre, observeStep, instructions, State.setPC, e.pc]
    refine fetchedAt ⟨21, by decide⟩ e.image e.running ?_ ?_ hret (.done _)
    · simp [retval, pre, relativeAddress, State.setPC, State.advancePC, State.writeReg64,
        State.writeReg, e.pc, BitVec.add_assoc]
    · simp [retval, pre, observeStep, instructions, relativeAddress, State.setPC, State.advancePC,
        State.writeReg64, State.writeReg, e.pc, BitVec.add_assoc]
  · exact decoded.2.symm
  · refine ⟨rfl, e.running, rfl, ?_, ?_⟩
    · exact decoded.1.symm
    · intro i h0 h3 h4 h5 h6 _
      change i ≠ 0#5 at h0
      change i ≠ 3#5 at h3
      change i ≠ 4#5 at h4
      change i ≠ 5#5 at h5
      change i ≠ 6#5 at h6
      simp [final, retval, pre, afterCapacity, widthState, State.setPC, State.advancePC,
        State.setPState, State.writeReg64, State.writeReg, State.readReg64, RegFile.read,
        RegFile.write, h0, h3, h4, h5, h6]

private theorem byteLoadIndexed (base : Word) (s : State)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 0) + s.readReg64 (.gpr 7)) 1 = true) :
    (program base).evalInst instructions[13] s =
      (s.writeReg64 (.gpr 3)
        ((s.mem.read8 (s.readReg64 (.gpr 0) + s.readReg64 (.gpr 7))).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.regs.read 0#5 + s.regs.read 7#5) 1 = true at allowed
  simp [instructions, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, extendVal, MemWidth.bytes, Memory.readSized, allowed,
    State.readReg64, State.writeReg, State.writeReg64]

private theorem loopCompare (base : Word) (s : State) :
    (program base).evalInst instructions[11] s =
      (s.setPState (compareFlags (s.readReg64 (.gpr 7)) (s.readReg64 (.gpr 4)))).advancePC := by
  exact stepCompare base s 7 4

private theorem loopBranchStep (base : Word) (s : State)
    (flags : s.pstate = compareFlags (s.readReg64 (.gpr 7)) (s.readReg64 (.gpr 4))) :
    (program base).evalInst instructions[12] s =
      if (s.readReg64 (.gpr 4)).toNat ≤ (s.readReg64 (.gpr 7)).toNat then s.setPC (s.pc + 20#64)
      else s.advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry]

private def loopNext (q : State) : State :=
  let n := q.readReg64 (.gpr 7)
  let addr := q.readReg64 (.gpr 0) + n
  let byte := q.mem.read8 addr
  let acc := appendByte (q.readReg64 (.gpr 6)) byte
  ((((q.setPState (compareFlags n (q.readReg64 (.gpr 4)))).writeReg64 (.gpr 3) (byte.zeroExtend 64)
    ).writeReg64 (.gpr 6) acc).writeReg64 (.gpr 7) (n + 1#64))

private def iterationTrace (base addr : Word) : List TraceEvent :=
  [(relativeAddress base 44, none, none), (relativeAddress base 48, none, none),
   (relativeAddress base 52, some (addr, 1), none), (relativeAddress base 56, none, none),
   (relativeAddress base 60, none, none), (relativeAddress base 64, none, none)]

private theorem executeIteration (base : Word) (q : State)
    (image : HasImage base q.mem) (running : q.status = .Running)
    (pc : q.pc = relativeAddress base 44)
    (readable : q.mem.canRead (q.readReg64 (.gpr 0) + q.readReg64 (.gpr 7)) 1 = true)
    (bound : (q.readReg64 (.gpr 7)).toNat < (q.readReg64 (.gpr 4)).toNat)
    {t trace} (suffix : Fetched (program base) (loopNext q) trace t) :
    Fetched (program base) q (iterationTrace base (q.readReg64 (.gpr 0) + q.readReg64 (.gpr 7)) ++ trace) t := by
  let acc := q.readReg64 (.gpr 6)
  let n := q.readReg64 (.gpr 7)
  let addr := q.readReg64 (.gpr 0) + n
  let byte := q.mem.read8 addr
  let s1 := (q.setPState (compareFlags n (q.readReg64 (.gpr 4)))).advancePC
  let s2 := s1.advancePC
  let s3 := (s2.writeReg64 (.gpr 3) (byte.zeroExtend 64)).advancePC
  let s4 := (s3.writeReg64 (.gpr 6) (appendByte acc byte)).advancePC
  let s5 := (s4.writeReg64 (.gpr 7) (n + 1#64)).advancePC
  have h1 : (program base).evalInst instructions[12] s1 = s2 := by
    rw [loopBranchStep base s1 rfl]
    exact if_neg (Nat.not_le_of_lt bound)
  have h2 : (program base).evalInst instructions[13] s2 = s3 :=
    byteLoadIndexed base s2 readable
  have h3 : (program base).evalInst instructions[14] s3 = s4 := by
    simp [instructions, Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical,
      s3, s4, s2, s1, appendByte, acc, State.setPState, State.readReg, State.readReg64, State.writeReg64,
      State.writeReg, State.advancePC, RegFile.read, RegFile.write, BitVec.or_comm]
  have h4 : (program base).evalInst instructions[15] s4 = s5 := by
    simp [instructions, Program.evalInst, execInstWithSvc, evalAddSub, AddWithCarry64, s4, s5, s3, s2, s1, n,
      State.setPState, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      State.advancePC, RegFile.read, RegFile.write]
    funext i
    split
    · apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_setWidth,
        Nat.add_comm, Nat.add_mod, Nat.mod_eq_of_lt (q.regs.regs 7#5).isLt]
    · rfl
  have h5 : (program base).evalInst instructions[16] s5 = loopNext q := by
    simp [instructions, Program.evalInst, execInstWithSvc, s5, s4, s3, s2, s1, loopNext, n, acc, addr, byte,
      State.setPC, State.setPState, State.writeReg64, State.writeReg, State.advancePC,
      BitVec.add_assoc]
  simp only [iterationTrace, List.cons_append, List.nil_append]
  refine fetchedAt ⟨11, by decide⟩ image running pc ?_ (loopCompare base q) ?_
  · simp [observeStep, instructions, pc]
  refine fetchedAt ⟨12, by decide⟩ image running ?_ ?_ h1 ?_
  · simp [s1, relativeAddress, pc, State.setPState, State.advancePC, BitVec.add_assoc]
  · simp [s1, observeStep, instructions, relativeAddress, pc, State.setPState, State.advancePC, BitVec.add_assoc]
  refine fetchedAt ⟨13, by decide⟩ image running ?_ ?_ h2 ?_
  · simp [s2, s1, relativeAddress, pc, State.setPState, State.advancePC, BitVec.add_assoc]
  · simp [s2, s1, observeStep, instructions, evalAddrMode, extendVal, MemWidth.bytes,
      relativeAddress, pc, State.setPState, State.advancePC, State.readReg64, BitVec.add_assoc]
  refine fetchedAt ⟨14, by decide⟩ image running ?_ ?_ h3 ?_
  · simp [s3, s2, s1, relativeAddress, pc, State.setPState, State.advancePC, State.writeReg64,
      State.writeReg, BitVec.add_assoc]
  · simp [s3, s2, s1, observeStep, instructions, relativeAddress, pc, State.setPState,
      State.advancePC, State.writeReg64, State.writeReg, BitVec.add_assoc]
  refine fetchedAt ⟨15, by decide⟩ image running ?_ ?_ h4 ?_
  · simp [s4, s3, s2, s1, relativeAddress, pc, State.setPState, State.advancePC,
      State.writeReg64, State.writeReg, BitVec.add_assoc]
  · simp [s4, s3, s2, s1, observeStep, instructions, relativeAddress, pc,
      State.setPState, State.advancePC, State.writeReg64, State.writeReg, BitVec.add_assoc]
  refine fetchedAt ⟨16, by decide⟩ image running ?_ ?_ h5 suffix
  · simp [s5, s4, s3, s2, s1, relativeAddress, pc, State.setPState, State.advancePC,
      State.writeReg64, State.writeReg, BitVec.add_assoc]
  · simp [s5, s4, s3, s2, s1, observeStep, instructions, relativeAddress, pc,
      State.setPState, State.advancePC, State.writeReg64, State.writeReg, BitVec.add_assoc]

private def succFinish (base out : Word) : List TraceEvent :=
  [(relativeAddress base 44, none, none), (relativeAddress base 48, none, none),
   (relativeAddress base 68, none, some (relativeAddress out 8, 8)),
   (relativeAddress base 72, none, none), (relativeAddress base 76, none, none)]

private def successState (q : State) : State :=
  let ps := compareFlags (q.readReg64 (.gpr 7)) (q.readReg64 (.gpr 4))
  let memory := q.mem.write64 (relativeAddress (q.readReg64 (.gpr 2)) 8) (q.readReg64 (.gpr 6))
  (((q.setPState ps).setMem memory).writeReg64 (.gpr 0) 0).setPC (q.readReg64 (.gpr 30))

private theorem executeFinish (base : Word) (q : State)
    (image : HasImage base q.mem) (running : q.status = .Running)
    (pc : q.pc = relativeAddress base 44)
    (bound : (q.readReg64 (.gpr 4)).toNat ≤ (q.readReg64 (.gpr 7)).toNat)
    (writable : q.mem.canWrite (relativeAddress (q.readReg64 (.gpr 2)) 8) 8 = true)
    (apart : Apart base imageBytes.length (relativeAddress (q.readReg64 (.gpr 2)) 8) 8) :
    Fetched (program base) q (succFinish base (q.readReg64 (.gpr 2))) (successState q) := by
  let ps := compareFlags (q.readReg64 (.gpr 7)) (q.readReg64 (.gpr 4))
  let memory := q.mem.write64 (relativeAddress (q.readReg64 (.gpr 2)) 8) (q.readReg64 (.gpr 6))
  let s1 := (q.setPState ps).advancePC
  let s2 := s1.setPC (relativeAddress base 68)
  let s3 := (s2.setMem memory).advancePC
  let s4 := (s3.writeReg64 (.gpr 0) 0).advancePC
  have h1 : (program base).evalInst instructions[12] s1 = s2 := by
    rw [loopBranchStep base s1 rfl]
    rw [if_pos (show (s1.readReg64 (.gpr 4)).toNat ≤ (s1.readReg64 (.gpr 7)).toNat from bound)]
    simp [s1, s2, pc, relativeAddress, State.setPC, State.setPState, State.advancePC, BitVec.add_assoc]
  have h2 : (program base).evalInst instructions[17] s2 = s3 :=
    wordStore base s2 6 2 8 writable
  have h3 : (program base).evalInst instructions[18] s3 = s4 := rfl
  have h4 : (program base).evalInst instructions[19] s4 = successState q := rfl
  have im : HasImage base memory := stableImage base _ q.mem _ image apart
  refine fetchedAt ⟨11, by decide⟩ image running pc ?_ (loopCompare base q) ?_
  · simp [observeStep, instructions, pc]
  refine fetchedAt ⟨12, by decide⟩ image running ?_ ?_ h1 ?_
  · simp [s1, relativeAddress, pc, State.setPState, State.advancePC, BitVec.add_assoc]
  · simp [s1, observeStep, instructions, relativeAddress, pc, State.setPState, State.advancePC, BitVec.add_assoc]
  refine fetchedAt ⟨17, by decide⟩ image running rfl ?_ h2 ?_
  · simp [s2, s1, observeStep, instructions, evalAddrMode, MemWidth.bytes, relativeAddress,
      State.setPState, State.setPC, State.advancePC, State.readReg64]
  refine fetchedAt ⟨18, by decide⟩ im running ?_ ?_ h3 ?_
  · simp [s3, s2, relativeAddress, State.setMem, State.setPC, State.advancePC, BitVec.add_assoc]
  · simp [s3, s2, observeStep, instructions, relativeAddress, State.setMem, State.setPC, State.advancePC,
      BitVec.add_assoc]
  refine fetchedAt ⟨19, by decide⟩ im running ?_ ?_ h4 (.done _)
  · simp [s4, s3, s2, relativeAddress, State.setMem, State.setPC, State.advancePC,
      State.writeReg64, State.writeReg, BitVec.add_assoc]
  · simp [s4, s3, s2, observeStep, instructions, relativeAddress, State.setMem, State.setPC,
      State.advancePC, State.writeReg64, State.writeReg, BitVec.add_assoc]

private def loopTrace (base input out : Word) (start : Nat) : Nat → List TraceEvent
  | 0 => succFinish base out
  | n + 1 => iterationTrace base (relativeAddress input start) ++ loopTrace base input out (start + 1) n

private structure LoopEntry (base : Word) (s q : State) (w n : Nat) : Prop where
  pc : q.pc = relativeAddress base 44
  running : q.status = .Running
  ambient : ambient q = ambient s
  onlyClobbered : ∀ i : BitVec 5, i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 6#5 → i ≠ 7#5 →
    q.readReg64 (.gpr i) = s.readReg64 (.gpr i)
  memory : q.mem = s.mem.write64 (output s) (BitVec.ofNat 64 w)
  widthReg : q.readReg64 (.gpr 4) = BitVec.ofNat 64 w
  cursorReg : q.readReg64 (.gpr 7) = BitVec.ofNat 64 n
  accReg : q.readReg64 (.gpr 6) = accumulator s.mem.read8 (input s) (n - 1)

private theorem outputApart (base : Word) (s : State) (e : Entry base s) (off : Nat) (small : off ≤ 8) :
    Apart base imageBytes.length (relativeAddress (output s) off) 8 := by
  intro i hi j hj eq
  apply e.separateCode (off + j) (by omega) i hi
  simpa only [relativeAddress, BitVec.ofNat_add, BitVec.add_assoc] using eq.symm

private theorem writeReadCell (s : State) (e : Entry base s) (w n : Nat)
    (accessible : n < (available s).toNat) :
    ((s.mem.write64 (output s) (BitVec.ofNat 64 w))).cells (relativeAddress (input s) n) =
      s.mem.cells (relativeAddress (input s) n) := by
  apply stableCell
  intro i hi same
  exact e.separateInput i (by omega) n accessible same.symm

private theorem writeReadByte (s : State) (e : Entry base s) (w n : Nat)
    (accessible : n < (available s).toNat) :
    (s.mem.write64 (output s) (BitVec.ofNat 64 w)).read8 (relativeAddress (input s) n) =
      s.mem.read8 (relativeAddress (input s) n) := by
  simp only [Memory.read8, writeReadCell s e w n accessible]

private theorem writeReadPerm (s : State) (e : Entry base s) (w n : Nat)
    (accessible : n < min (available s).toNat 8) :
    (s.mem.write64 (output s) (BitVec.ofNat 64 w)).canRead (relativeAddress (input s) n) 1 = true := by
  have a := stableAll (relativeAddress (input s) n) 1 (m := s.mem.write64 (output s) (BitVec.ofNat 64 w))
    (n := s.mem) fun i hi => by
      have : i = 0 := by omega
      subst i
      simpa using writeReadCell s e w n (by omega)
  simpa only [Memory.canRead, a.1, a.2] using e.readInput n accessible

private theorem writeWritePerm (s : State) (e : Entry base s) (w : Nat) :
    (s.mem.write64 (output s) (BitVec.ofNat 64 w)).canWrite (relativeAddress (output s) 8) 8 = true := by
  have cells (i : Nat) (small : i < 8) :
      (s.mem.write64 (output s) (BitVec.ofNat 64 w)).cells
          (relativeAddress (output s) 8 + BitVec.ofNat 64 i) =
        s.mem.cells (relativeAddress (output s) 8 + BitVec.ofNat 64 i) := by
    apply stableCell
    intro j hj same
    have eq : (output s) + (8#64 + BitVec.ofNat 64 i) = (output s) + BitVec.ofNat 64 j := by
      simpa only [relativeAddress, BitVec.add_assoc] using same
    have eq' : 8#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
      simpa only [BitVec.add_comm (output s), BitVec.add_sub_cancel] using
        congrArg (fun z => z - output s) eq
    have numbers := congrArg BitVec.toNat eq'
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : j < 2^64), Nat.mod_eq_of_lt (by omega : 8 + i < 2^64)] at numbers
    omega
  have a := stableAll (relativeAddress (output s) 8) 8 cells
  simpa only [Memory.canWrite, a.1, a.2] using e.writeValue

private theorem runLoop (base : Word) (s : State) (e : Entry base s) (w n remaining : Nat) (q : State)
    (small : w ≤ 8) (fits : w ≤ (available s).toNat)
    (cursor : 1 ≤ n) (finish : n + remaining = w) (entry : LoopEntry base s q w n) :
    ∃ t, Fetched (program base) q (loopTrace base (input s) (output s) n remaining) t ∧
      t.mem = (s.mem.write64 (output s) (BitVec.ofNat 64 w)).write64 (relativeAddress (output s) 8)
        (accumulator s.mem.read8 (input s) (w - 1)) ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.status = .Running ∧ ambient t = ambient s ∧
      t.readReg64 (.gpr 0) = 0#64 ∧
      (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 6#5 → i ≠ 7#5 →
        t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  have hinput : q.readReg64 (.gpr 0) = input s := entry.onlyClobbered 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hout : q.readReg64 (.gpr 2) = output s := entry.onlyClobbered 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlr : q.readReg64 (.gpr 30) = s.readReg64 (.gpr 30) := entry.onlyClobbered 30 (by decide) (by decide) (by decide) (by decide) (by decide)
  have im : HasImage base q.mem := by
    rw [entry.memory]
    simpa [relativeAddress] using stableImage base (output s) s.mem (BitVec.ofNat 64 w) e.image (by
      simpa [relativeAddress] using outputApart base s e 0 (by decide))
  induction remaining generalizing n q with
  | zero =>
    have nw : n = w := by omega
    have bound : (q.readReg64 (.gpr 4)).toNat ≤ (q.readReg64 (.gpr 7)).toNat := by
      rw [entry.widthReg, entry.cursorReg, nw]
      exact Nat.le_refl _
    have writable : q.mem.canWrite (relativeAddress (q.readReg64 (.gpr 2)) 8) 8 = true := by
      rw [entry.memory, hout]
      exact writeWritePerm s e w
    have apart := outputApart base s e 8 (by decide)
    rw [← hout] at apart
    refine ⟨successState q, ?_, ?_, ?_, entry.running, ?_, rfl, ?_⟩
    · have h := executeFinish base q im entry.running entry.pc bound writable apart
      rw [hout] at h
      exact h
    · change q.mem.write64 (relativeAddress (q.readReg64 (.gpr 2)) 8) (q.readReg64 (.gpr 6)) = _
      rw [entry.memory, hout, entry.accReg, nw]
    · exact hlr
    · exact entry.ambient
    · intro i h0 h3 h4 h5 h6 h7
      change (q.writeReg64 (.gpr 0) 0).readReg64 (.gpr i) = _
      simpa [State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write,
        h0] using entry.onlyClobbered i h3 h4 h5 h6 h7
  | succ r ih =>
    have readable : q.mem.canRead (q.readReg64 (.gpr 0) + q.readReg64 (.gpr 7)) 1 = true := by
      rw [entry.memory, hinput, entry.cursorReg]
      exact writeReadPerm s e w n (by omega)
    have bound : (q.readReg64 (.gpr 7)).toNat < (q.readReg64 (.gpr 4)).toNat := by
      rw [entry.widthReg, entry.cursorReg]
      simp [Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.mod_eq_of_lt (by omega : w < 2^64)]
      omega
    have sameByte : q.mem.read8 (q.readReg64 (.gpr 0) + q.readReg64 (.gpr 7)) =
        s.mem.read8 (relativeAddress (input s) n) := by
      rw [entry.memory, hinput, entry.cursorReg]
      exact writeReadByte s e w n (by omega)
    have next : LoopEntry base s (loopNext q) w (n + 1) := by
      refine ⟨entry.pc, entry.running, entry.ambient, ?_, entry.memory, ?_, ?_, ?_⟩
      · intro i h3 h4 h5 h6 h7
        simpa [loopNext, State.readReg64, State.setPState, State.writeReg64, State.writeReg,
          RegFile.read, RegFile.write, h3, h6, h7] using entry.onlyClobbered i h3 h4 h5 h6 h7
      · exact entry.widthReg
      · change q.readReg64 (.gpr 7) + 1#64 = BitVec.ofNat 64 (n + 1)
        rw [entry.cursorReg, BitVec.ofNat_add]
      · change appendByte (q.readReg64 (.gpr 6))
            (q.mem.read8 (q.readReg64 (.gpr 0) + q.readReg64 (.gpr 7))) = _
        rw [entry.accReg, sameByte, show n + 1 - 1 = (n - 1) + 1 by omega, accumulator_succ,
          show n - 1 + 1 = n by omega]
    obtain ⟨t, tail, result⟩ := ih (n + 1) (loopNext q) (by omega) (by omega) next
      hinput hout hlr im
    refine ⟨t, ?_, result⟩
    have step := executeIteration base q im entry.running entry.pc readable bound tail
    simpa only [loopTrace, hinput, entry.cursorReg, relativeAddress] using step

private theorem firstMask (b : BitVec 8) : b.zeroExtend 64 &&& 63#64 = firstPayload b := by
  have z : b.toNat < 2^64 := by have := b.isLt; omega
  apply BitVec.eq_of_toNat_eq
  simp [firstPayload, BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt z]

private def initializedLoop (s : State) : State :=
  let width := tagWidth (s.mem.read8 (input s))
  let m := s.mem.write64 (output s) (BitVec.ofNat 64 width)
  let accum := firstPayload (s.mem.read8 (input s))
  ((((afterCapacity s).setMem m).writeReg64 (.gpr 6) accum).writeReg64 (.gpr 7) 1
    ).setPC (relativeAddress s.pc 44)

set_option maxHeartbeats 400000 in
private theorem initializeLoop (base : Word) (s : State) (e : Entry base s) :
    let trace := [(relativeAddress base 32, none, some (output s, 8)),
      (relativeAddress base 36, none, none), (relativeAddress base 40, none, none)]
    ∀ t rest, Fetched (program base) (initializedLoop s) rest t →
      Fetched (program base) ((afterCapacity s).advancePC) (trace ++ rest) t := by
  dsimp only
  intro t rest suffix
  let a := (afterCapacity s).advancePC
  let b := (a.setMem (initializedLoop s).mem).advancePC
  let c := (b.writeReg64 (.gpr 6) (firstPayload (s.mem.read8 (input s)))).advancePC
  have h0 : (program base).evalInst instructions[8] a = b := by
    have p : a.mem.canWrite (a.readReg64 (.gpr 2) + 0) 8 = true := by
      simpa [a, afterCapacity, widthState, output, State.setPState, State.setPC,
        State.advancePC, State.readReg64, State.writeReg64, State.writeReg, RegFile.read,
        RegFile.write] using e.writeOutput
    rw [show instructions[8] = .str .X64 (.gpr 4) (.Offset (.gpr 2) 0) from rfl, wordStore _ _ _ _ _ p]
    simp [a, b, afterCapacity, widthState, initializedLoop, output, State.setPState, State.setPC,
      State.setMem, State.advancePC, State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write]
  have h1 : (program base).evalInst instructions[9] b = c := by
    simp [b, c, a, afterCapacity, widthState, initializedLoop, instructions, Program.evalInst,
      execInstWithSvc, evalLogical, State.setPC, State.setMem, State.setPState, State.advancePC,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, RegFile.read, RegFile.write,
      firstMask]
  have h2 : (program base).evalInst instructions[10] c = initializedLoop s := by
    simp [c, b, a, afterCapacity, widthState, initializedLoop, instructions, Program.evalInst, execInstWithSvc,
      State.setPC, State.setMem, State.setPState, State.advancePC, State.writeReg64, State.writeReg,
      relativeAddress, BitVec.add_assoc]
  have changed : HasImage base b.mem :=
    stableImage base (output s) s.mem _ e.image (by
      simpa [relativeAddress] using outputApart base s e 0 (by decide))
  simp only [List.cons_append, List.nil_append]
  refine fetchedAt ⟨8, by decide⟩ e.image e.running ?_ ?_ h0 ?_
  · simp [a, afterCapacity, widthState, relativeAddress, e.pc, State.setPC, State.setPState,
      State.advancePC, State.writeReg64, State.writeReg, BitVec.add_assoc]
  · simp [a, afterCapacity, widthState, observeStep, instructions, evalAddrMode, MemWidth.bytes, output,
      relativeAddress, e.pc, State.setPC, State.setPState, State.advancePC, State.readReg64,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, BitVec.add_assoc]
  refine fetchedAt ⟨9, by decide⟩ changed e.running ?_ ?_ h1 ?_
  · simp [b, a, afterCapacity, widthState, relativeAddress, e.pc, State.setPC, State.setPState,
      State.setMem, State.advancePC, State.writeReg64, State.writeReg, BitVec.add_assoc]
  · simp [b, a, afterCapacity, widthState, observeStep, instructions, relativeAddress, e.pc,
      State.setPC, State.setPState, State.setMem, State.advancePC, State.writeReg64,
      State.writeReg, BitVec.add_assoc]
  refine fetchedAt ⟨10, by decide⟩ changed e.running ?_ ?_ h2 suffix
  · simp [c, b, a, afterCapacity, widthState, relativeAddress, e.pc, State.setPC, State.setPState,
      State.setMem, State.advancePC, State.writeReg64, State.writeReg, BitVec.add_assoc]
  · simp [c, b, a, afterCapacity, widthState, observeStep, instructions, relativeAddress, e.pc,
      State.setPC, State.setPState, State.setMem, State.advancePC, State.writeReg64,
      State.writeReg, BitVec.add_assoc]

private theorem loopTrace_eq (base input out : Word) (start count : Nat) :
    loopTrace base input out start count =
      ((List.range count).flatMap fun i => iterationTrace base (relativeAddress input (i + start))) ++
        succFinish base out := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    simp only [loopTrace, ih, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      Function.comp_def, Nat.zero_add, List.append_assoc]
    have eq (i : Nat) : i.succ + start = i + (start + 1) := by omega
    simp [eq]

set_option maxHeartbeats 400000 in
private theorem success (base : Word) (s : State) (e : Entry base s)
    (nonzero : available s ≠ 0#64) (fits : tagWidth (s.mem.read8 (input s)) ≤ (available s).toNat) :
    ∃ t, Fetched (program base) s (expectedTrace base s) t ∧ t.mem = referenceMemory s ∧
      NormalReturn s t ∧ (expectedTrace base s).length ≤ expectedSteps := by
  let w := tagWidth (s.mem.read8 (input s))
  have limits := width_bounds (s.mem.read8 (input s))
  have entry : LoopEntry base s (initializedLoop s) w 1 := by
    refine ⟨?_, e.running, rfl, ?_, rfl, rfl, rfl, rfl⟩
    · simp [initializedLoop, State.setPC, e.pc]
    · intro i h3 h4 h5 h6 h7
      simp [initializedLoop, afterCapacity, widthState, State.setPC, State.setMem, State.setPState,
        State.advancePC, State.readReg64, State.writeReg64, State.writeReg, RegFile.read,
        RegFile.write, h3, h4, h5, h6, h7]
  obtain ⟨t, exec, mem, pc, running, am, ok, regs⟩ :=
    runLoop base s e w 1 (w - 1) (initializedLoop s) limits.2 fits (by omega) (by omega) entry
  have decoded := reference_cases (available s) s.mem.read8 (input s) s.mem
    (fun k v => (s.mem.write64 (output s) k).write64 (relativeAddress (output s) 8) v)
  have fitPos : available s ≠ 0 ∧ width (available s) s.mem.read8 (input s) ≤ (available s).toNat := by
    exact ⟨nonzero, by simpa only [← selectedWidth_eq s nonzero] using fits⟩
  dsimp only at decoded
  simp only [if_pos fitPos] at decoded
  have widthEq : width (available s) s.mem.read8 (input s) = w := selectedWidth_eq s nonzero
  rw [widthEq] at decoded
  have dmem : referenceMemory s =
      (s.mem.write64 (output s) (BitVec.ofNat 64 w)).write64 (relativeAddress (output s) 8)
        (accumulator s.mem.read8 (input s) (w - 1)) := by
    exact decoded.2
  have pathShape : expectedTrace base s =
      prefixTrace base (input s) (availablePtr s) ++
        (relativeAddress base 24, none, none) :: (relativeAddress base 28, none, none) ::
        ([(relativeAddress base 32, none, some (output s, 8)), (relativeAddress base 36, none, none),
          (relativeAddress base 40, none, none)] ++ loopTrace base (input s) (output s) 1 (w - 1)) := by
    simp [expectedTrace, path, nonzero, selectedWidth_eq s nonzero, fits, prefixTrace,
      loopTrace_eq, iterationTrace, succFinish, relativeAddress, w, List.append_assoc]
  refine ⟨t, ?_, mem.trans dmem.symm, ?_, ?_⟩
  · rw [pathShape]
    apply capacityPrefix base s e nonzero
    rw [if_pos fits]
    exact initializeLoop base s e t _ exec
  · exact ⟨pc, running, am, ok.trans decoded.1.symm, regs⟩
  · rw [pathShape]
    have stepBound (start count : Nat) :
        (loopTrace base (input s) (output s) start count).length = 6 * count + 5 := by
      induction count generalizing start with
      | zero => rfl
      | succ count ih =>
        simp [loopTrace, iterationTrace, ih]
        omega
    simp [prefixTrace, stepBound, expectedSteps]
    omega

private theorem contract : Contract := by
  intro base s e
  by_cases hz : available s = 0#64
  · exact empty base s e hz
  by_cases fits : tagWidth (s.mem.read8 (input s)) ≤ (available s).toNat
  · exact success base s e hz fits
  · exact truncated base s e hz (Nat.lt_of_not_ge fits)

theorem public_trace : PublicTrace := by
  intro b₁ b₂ s₁ s₂ _ _ base wire count out _ length selector
  unfold expectedTrace
  rw [base, wire, count, out, length, selector]

theorem equal : EqualExpected :=
  ⟨contract, contract, contract, contract, contract, contract, contract, contract, contract, contract,
   contract, contract, contract, contract, contract, contract, contract, contract, contract,
   public_trace, public_trace, public_trace, public_trace, contract, public_trace,
   contract, contract, contract, contract⟩

#print axioms image_decodes
#print axioms empty
#print axioms truncated
#print axioms executeIteration
#print axioms equal
end Quic.Vget.ARM64
