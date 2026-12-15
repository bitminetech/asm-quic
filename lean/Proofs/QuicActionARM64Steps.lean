import Expected.QuicActionARM64
import Proofs.QuicActionGeometry

namespace Quic.Action.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false

abbrev g (r : BitVec 5) : Reg := .gpr r

def ld (dst src : BitVec 5) (off : Address := 0) : Instr :=
  .ldr .W64 .X64 false (g dst) (.Offset (g src) off)

def st (src dst : BitVec 5) (off : Address := 0) : Instr :=
  .str .X64 (g src) (.Offset (g dst) off)

def mov (r : BitVec 5) (v : BitVec 16) : Instr := .moveWide .W64 .MOVZ (g r) v 0

def plus (d a b : BitVec 5) : Instr := .addSubShift .W64 .ADD (g d) (g a) (g b) .LSL 0
def minus (d a b : BitVec 5) : Instr := .addSubShift .W64 .SUB (g d) (g a) (g b) .LSL 0
def compare (a b : BitVec 5) : Instr := .addSubShift .W64 .SUBS .xzr (g a) (g b) .LSL 0
def bump (d a : BitVec 5) (b : BitVec 12) : Instr := .addSubImm .W64 .ADD (g d) (g a) b false
def reduce (r : BitVec 5) (b : BitVec 12) : Instr := .addSubImm .W64 .SUBS (g r) (g r) b false

def instructions : List Instr :=
  [ld 9 0 16, ld 10 0, bump 11 9 24, minus 10 10 11, ld 12 1 8, compare 10 12,
   .bCond .CC 68, ld 13 1, plus 14 0 11, st 12 14, st 13 14 8, plus 9 9 12,
   bump 14 14 16, reduce 12 16, .bCond .EQ 20, .str .X64 .xzr (.Offset (g 14) 0),
   bump 14 14 8, reduce 12 8, .bCond .NE (-12), st 9 0 16, st 11 2,
   mov 0 0, .ret .lr, mov 0 1, .ret .lr]

theorem decoded : armWords.map decode = instructions.map some := by decide +kernel

theorem fetched {base : Address} {m : Memory} (loaded : HasImage base m) (i : Fin armWords.length) :
    (program base).fetchMem m (site base i.val) = some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have dec := congrArg (fun xs : List (Option Instr) => xs[i.val]?) decoded
  simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt),
    Option.map_some, Option.some.injEq] at dec
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp [aligned, executable, word, dec]
  rfl

theorem subtract (a b : Address) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  ac_rfl

def flags (a b : Address) : PState := (AddWithCarry64 a (~~~b) true).2

theorem carry (a b : Address) : (flags a b).c = decide (b.toNat ≤ a.toNat) := by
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

theorem zeroFlag (a b : Address) : (flags a b).z = (a == b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0) = _
  rw [subtract]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

theorem addValue (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

def reg (s : State) (i : BitVec 5) : Address := s.readReg64 (g i)

theorem stored (p : Program) (s : State) (dst : BitVec 5) (src : Reg) (off : Address)
    (allow : s.mem.canWrite (reg s dst + off) 8 = true) :
    p.evalInst (.str .X64 src (.Offset (g dst) off)) s =
      (s.setMem (s.mem.write64 (reg s dst + off) (s.readReg64 src))).advancePC := by
  unfold reg g at allow
  simp [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, reg, g, allow]

theorem loaded (p : Program) (s : State) (dst src : BitVec 5) (off : Address)
    (allow : s.mem.canRead (reg s src + off) 8 = true) :
    p.evalInst (ld dst src off) s =
      (s.writeReg64 (g dst) (s.mem.read64 (reg s src + off))).advancePC := by
  unfold reg g at allow
  simp [ld, Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allow, State.writeReg, reg, g]

theorem added (p : Program) (s : State) (d a b : BitVec 5) :
    p.evalInst (plus d a b) s = (s.writeReg64 (g d) (reg s a + reg s b)).advancePC := by
  simp [plus, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, addValue, reg]

theorem subtracted (p : Program) (s : State) (d a b : BitVec 5) :
    p.evalInst (minus d a b) s = (s.writeReg64 (g d) (reg s a - reg s b)).advancePC := by
  simp [minus, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, subtract, reg]

theorem compared (p : Program) (s : State) (a b : BitVec 5) :
    p.evalInst (compare a b) s = (s.setPState (flags (reg s a) (reg s b))).advancePC := by
  simp [compare, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, flags, reg]

theorem bumped (p : Program) (s : State) (d a : BitVec 5) (b : BitVec 12) :
    p.evalInst (bump d a b) s = (s.writeReg64 (g d) (reg s a + b.zeroExtend 64)).advancePC := by
  simp [bump, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, addValue, reg]

theorem reduced (p : Program) (s : State) (r : BitVec 5) (b : BitVec 12) :
    p.evalInst (reduce r b) s =
      ((s.writeReg64 (g r) (reg s r - b.zeroExtend 64)).setPState
        (flags (reg s r) (b.zeroExtend 64))).advancePC := by
  simp [reduce, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, subtract, reg, flags, State.setPState, State.writeReg64]

theorem moved (p : Program) (s : State) (d : BitVec 5) (v : BitVec 16) :
    p.evalInst (mov d v) s = (s.writeReg64 (g d) (v.zeroExtend 64)).advancePC := by
  simp [mov, Program.evalInst, execInstWithSvc, State.writeReg]

end Quic.Action.ARM64
