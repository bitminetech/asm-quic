import Proofs.QuicDerWrapARM64Loop
import Proofs.QuicDerWrapBaseline

namespace Quic.DerWrap.ARM64

open Arm64 Quic.Baseline

set_option linter.unusedSimpArgs false

local notation "⟦" n "⟧" => instructions[n]

theorem framePC (s : CPU) (pc : Word) : CoreFrame s (s.setPC pc) :=
  ⟨fun _ _ => rfl, by cases s; rfl⟩

theorem frameMem (s : CPU) (m : Memory) : CoreFrame s (s.setMem m) :=
  ⟨fun _ _ => rfl, by cases s; rfl⟩

theorem framePS (s : CPU) (p : PState) : CoreFrame s (s.setPState p) :=
  ⟨fun _ _ => rfl, by cases s; rfl⟩

theorem frameReg (s : CPU) (r : BitVec 5) (v : Word) (h : r.toNat ≤ 6) :
    CoreFrame s (s.writeReg64 (g r) v) := by
  have low : r ≠ 31#5 := by intro eq; subst r; contradiction
  refine ⟨?_, ?_⟩
  · intro q hq
    have different : q ≠ r := by intro eq; subst q; omega
    simp [State.writeReg64, RegFile.read, RegFile.write, low, different]
  · simp only [State.writeReg64]

theorem readWord (p : Program) (s : CPU) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (reg s b + off) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (g d) (.Offset (g b) off)) s =
      (s.writeReg64 (g d) (s.mem.read64 (reg s b + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

theorem readByte (p : Program) (s : CPU) (d b : BitVec 5)
    (allowed : s.mem.canRead (reg s b) 1 = true) :
    p.evalInst (.ldr .W32 .B8 false (g d) (.Offset (g b) 0)) s =
      (s.writeReg64 (g d) ((s.mem.read8 (reg s b)).zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg,
    State.writeReg32, State.writeReg64, BitVec.setWidth_setWidth_of_le]

theorem addWord (p : Program) (s : CPU) (d a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .ADD (g d) (g a) (g b) .LSL 0) s =
      (s.writeReg64 (g d) (reg s a + reg s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, noCarryAdd]

theorem subWord (p : Program) (s : CPU) (d a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .SUB (g d) (g a) (g b) .LSL 0) s =
      (s.writeReg64 (g d) (reg s a - reg s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, subCarry]

theorem nextSite (base : Word) (index : Nat) (s : CPU)
    (current : s.pc = site base index) :
    s.advancePC = s.setPC (site base (index + 1)) := by
  simp [State.advancePC, State.setPC, site, atOffset, current, Nat.mul_succ, BitVec.ofNat_add,
    BitVec.add_assoc]

theorem condLT (a b : Word) : ConditionHolds .CC (compareFlags a b) = decide (a < b) := by
  simp only [ConditionHolds, compareCarry, BitVec.lt_def]
  by_cases h : a.toNat < b.toNat
  · have ge : ¬ b.toNat ≤ a.toNat := by omega
    simp [h, ge]
  · have ge : b.toNat ≤ a.toNat := by omega
    simp [h, ge]

theorem compareImm (p : Program) (s : CPU) (a : BitVec 5) (v : BitVec 12) :
    p.evalInst (.addSubImm .W64 .SUBS .xzr (g a) v false) s =
      (s.setPState (compareFlags (reg s a) (v.zeroExtend 64))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, State.readReg64, State.writeReg64, State.setPState, compareFlags]

theorem condBranch (base : Word) (s : CPU) (i j : Nat) (off : Word) (cond : CondCode)
    (pc : s.pc = site base i)
    (target : BitVec.ofNat 64 (4 * i) + off = BitVec.ofNat 64 (4 * j)) :
    (program base).evalInst (.bCond cond off) s =
      s.setPC (site base (if ConditionHolds cond s.pstate then j else i + 1)) := by
  cases flag : ConditionHolds cond s.pstate
  · simp [Program.evalInst, execInstWithSvc, flag, nextSite base i s pc]
  · simp [Program.evalInst, execInstWithSvc, flag, pc, site, atOffset, BitVec.add_assoc, target]

theorem compareOffset (p : Program) (s : CPU) (i j : Nat) (off : Word) (c : BitVec 5)
    (pc : s.pc = site base i)
    (target : BitVec.ofNat 64 (4 * i) + off = BitVec.ofNat 64 (4 * j)) :
    p.evalInst (.cbz .W64 false (g c) off) s =
      s.setPC (site base (if reg s c = 0 then j else i + 1)) := by
  by_cases h : reg s c = 0
  · simp [Program.evalInst, execInstWithSvc, State.readReg, h, pc, site, atOffset,
      BitVec.add_assoc, target]
  · have h' : State.readReg64 s (g c) ≠ 0#64 := h
    simp [Program.evalInst, execInstWithSvc, State.readReg, reg, h', nextSite base i s pc]

theorem jumpOffset (p : Program) (s : CPU) (i j : Nat) (off : Word)
    (pc : s.pc = site base i)
    (target : BitVec.ofNat 64 (4 * i) + off = BitVec.ofNat 64 (4 * j)) :
    p.evalInst (.b off) s = s.setPC (site base j) := by
  simp [Program.evalInst, execInstWithSvc, pc, site, atOffset, BitVec.add_assoc, target]

theorem storeByte (p : Program) (s : CPU) (r d : BitVec 5) (different : r ≠ d)
    (permit : s.mem.canWrite (reg s d) 1 = true) :
    p.evalInst (.str .B8 (g r) (.PostIndex (g d) 1)) s =
      ((s.setMem (s.mem.write8 (reg s d) ((reg s r).setWidth 8))).writeReg64 (g d)
        (reg s d + 1)).advancePC := by
  have grant : s.mem.canWrite (if d = 31#5 then 0#64 else s.regs.read d) 1 = true := by
    simpa [reg, g, State.readReg64] using permit
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.writeSized, grant, State.readReg64, State.writeReg64,
    State.setMem, different, BitVec.setWidth_setWidth_of_le]

theorem moveByte (p : Program) (s : CPU) (r : BitVec 5) (b : BitVec 16) :
    p.evalInst (.moveWide .W32 .MOVZ (g r) b 0) s =
      (s.writeReg64 (g r) (b.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg, State.writeReg32,
    State.writeReg64, BitVec.setWidth_setWidth_of_le]

theorem moveReg (p : Program) (s : CPU) (r q : BitVec 5) :
    p.evalInst (.logicalShift .W64 .ORR (g r) .xzr (g q) .LSL 0) s =
      (s.writeReg64 (g r) (reg s q)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.readReg64]

theorem shiftWord (p : Program) (s : CPU) (r q : BitVec 5) :
    p.evalInst (.bitfield .W64 .UBFM (g r) (g q) 8 63) s =
      (s.writeReg64 (g r) (reg s q >>> 8)).advancePC := by
  have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp [eq, Program.evalInst, execInstWithSvc, evalBitfield, State.readReg, State.writeReg,
    State.writeReg64]

def sourceWord (s : CPU) : Word := s.mem.read64 (reg s 1 + 16)
def destinationWord (s : CPU) : Word := s.mem.read64 (reg s 1 + 24)
def countWord (s : CPU) : Word := s.mem.read64 (reg s 1 + 8)
def tagByte (s : CPU) : Byte := s.mem.read8 (reg s 1)

def argumentsTrace (base : Word) (args : Word) : List Access :=
  [readEvent base 0 (args + 16) 8, plain base 1, readEvent base 2 (args + 24) 8,
    plain base 3, readEvent base 4 (args + 8) 8, readEvent base 5 args 1, plain base 6]

def afterArguments (base : Word) (s : CPU) : CPU :=
  let dest := reg s 2 + destinationWord s
  let a := (s.writeReg64 (g 0) (reg s 0 + sourceWord s)).writeReg64 (g 2) dest
  let b := (a.writeReg64 (g 4) (countWord s)).writeReg64 (g 5) ((tagByte s).zeroExtend 64)
  (b.writeReg64 (g 6) dest).setPC (site base 7)

theorem argumentsFrame (base : Word) (s : CPU) : CoreFrame s (afterArguments base s) :=
  (frameReg _ 0 _ (by decide)).trans <| (frameReg _ 2 _ (by decide)).trans <|
  (frameReg _ 4 _ (by decide)).trans <| (frameReg _ 5 _ (by decide)).trans <|
  (frameReg _ 6 _ (by decide)).trans <| framePC _ _

theorem readArguments
    (pc : s.pc = site base 0) (away : ∀ i < 30, site base i ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running)
    (srcRead : s.mem.canRead (reg s 1 + 16) 8 = true)
    (dstRead : s.mem.canRead (reg s 1 + 24) 8 = true)
    (countRead : s.mem.canRead (reg s 1 + 8) 8 = true)
    (tagRead : s.mem.canRead (reg s 1) 1 = true) :
    Segment base resume s (argumentsTrace base (reg s 1)) (afterArguments base s) := by
  let a := (s.writeReg64 (g 5) (sourceWord s)).setPC (site base 1)
  let b := (a.writeReg64 (g 0) (reg s 0 + sourceWord s)).setPC (site base 2)
  let c := (b.writeReg64 (g 5) (destinationWord s)).setPC (site base 3)
  let d := (c.writeReg64 (g 2) (reg s 2 + destinationWord s)).setPC (site base 4)
  let e := (d.writeReg64 (g 4) (countWord s)).setPC (site base 5)
  let f := (e.writeReg64 (g 5) ((tagByte s).zeroExtend 64)).setPC (site base 6)
  have atA : (program base).evalInst ⟦0⟧ s = a := by
    change (program base).evalInst (.ldr .W64 .X64 false (g 5) (.Offset (g 1) 16)) s = a
    rw [readWord _ _ _ _ _ srcRead]
    exact nextSite base 0 _ pc
  have atB : (program base).evalInst ⟦1⟧ a = b := by
    change (program base).evalInst (.addSubShift .W64 .ADD (g 0) (g 0) (g 5) .LSL 0) a = b
    rw [addWord]
    exact nextSite base 1 _ rfl
  have atC : (program base).evalInst ⟦2⟧ b = c := by
    change (program base).evalInst (.ldr .W64 .X64 false (g 5) (.Offset (g 1) 24)) b = c
    rw [readWord _ b 5 1 24 (show b.mem.canRead (reg b 1 + 24) 8 = true from dstRead)]
    exact nextSite base 2 _ rfl
  have atD : (program base).evalInst ⟦3⟧ c = d := by
    change (program base).evalInst (.addSubShift .W64 .ADD (g 2) (g 2) (g 5) .LSL 0) c = d
    rw [addWord]
    exact nextSite base 3 _ rfl
  have atE : (program base).evalInst ⟦4⟧ d = e := by
    change (program base).evalInst (.ldr .W64 .X64 false (g 4) (.Offset (g 1) 8)) d = e
    rw [readWord _ d 4 1 8 (show d.mem.canRead (reg d 1 + 8) 8 = true from countRead)]
    exact nextSite base 4 _ rfl
  have atF : (program base).evalInst ⟦5⟧ e = f := by
    change (program base).evalInst (.ldr .W32 .B8 false (g 5) (.Offset (g 1) 0)) e = f
    rw [readByte _ e 5 1 (show e.mem.canRead (reg e 1) 1 = true from tagRead)]
    exact nextSite base 5 _ rfl
  have atG : (program base).evalInst ⟦6⟧ f = afterArguments base s := by
    change (program base).evalInst (.logicalShift .W64 .ORR (g 6) .xzr (g 2) .LSL 0) f = _
    rw [moveReg, nextSite base 6 _ rfl]
    simp [afterArguments, f, e, d, c, b, a, State.setPC, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write]
    funext i
    by_cases h : i = 5#5 <;> simp [h]
  unfold argumentsTrace
  refine advance ⟨0, by decide⟩ pc (away 0 (by decide)) live img atA ?_ <|
    advance ⟨1, by decide⟩ rfl (away 1 (by decide)) live img atB rfl <|
    advance ⟨2, by decide⟩ rfl (away 2 (by decide)) live img atC rfl <|
    advance ⟨3, by decide⟩ rfl (away 3 (by decide)) live img atD rfl <|
    advance ⟨4, by decide⟩ rfl (away 4 (by decide)) live img atE rfl <|
    advance ⟨5, by decide⟩ rfl (away 5 (by decide)) live img atF ?_ <|
    advance ⟨6, by decide⟩ rfl (away 6 (by decide)) live img atG rfl <| .atEnd _
  · simp [observe, instructions, evalAddrMode, pc, readEvent]
  · simp [observe, instructions, evalAddrMode, readEvent, e, d, c, b, a,
      State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]

end Quic.DerWrap.ARM64
