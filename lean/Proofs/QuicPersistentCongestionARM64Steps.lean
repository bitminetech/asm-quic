import Expected.QuicPersistentCongestionARM64
import Proofs.QuicPersistentCongestionArithmetic

namespace Quic.PersistentCongestion.ARM64

open Arm64

theorem add_result (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  change ((0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64).toNat = _
  simp only [BitVec.zero_add, BitVec.toNat_setWidth, BitVec.toNat_add]
  have aBound := a.isLt
  have bBound := b.isLt
  omega

theorem add_carry (a b : Word) :
    (AddWithCarry64 a b false).2.c = decide (carry a b) := by
  have aBound := a.isLt
  have bBound := b.isLt
  let wide : BitVec 65 := b.setWidth 65 + a.setWidth 65
  change (0#65 + wide).msb = _
  rw [BitVec.zero_add, BitVec.msb_eq_decide]
  have wideNat : wide.toNat = a.toNat + b.toNat := by
    simp only [wide, BitVec.toNat_add, BitVec.toNat_setWidth]
    omega
  rw [wideNat]
  rfl

theorem compare_carry (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  have aBound := a.isLt
  have bBound := b.isLt
  let sum : BitVec 65 := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem lsr62 (dst src : Word) : evalBitfield .W64 .UBFM dst src 62 63 = src >>> 62 := rfl

theorem lsl2 (dst src : Word) : evalBitfield .W64 .UBFM dst src 62 61 = src <<< 2 := rfl


def addFlags (a b : Word) : PState := (AddWithCarry64 a b false).2

def cmpFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem load_word (prog : Program) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true) :
    prog.evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (s.readReg64 (.gpr b) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

theorem store_word (prog : Program) (s : State) (d : Reg) (b : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr b) + off) 8 = true) :
    prog.evalInst (.str .X64 d (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr b) + off) (s.readReg64 d))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]

theorem add_inst (prog : Program) (s : State) (d a b : BitVec 5) :
    prog.evalInst (.addSubShift .W64 .ADDS (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
      let x := s.readReg64 (.gpr a)
      let y := s.readReg64 (.gpr b)
      ((s.writeReg64 (.gpr d) (x + y)).setPState (addFlags x y)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, addFlags, add_result]

theorem compare_inst (prog : Program) (s : State) (a b : BitVec 5) :
    prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (s.setPState (cmpFlags (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, cmpFlags]

theorem csel_inst (prog : Program) (s : State) :
    prog.evalInst (.condSelect .W64 .CSEL (.gpr 2) (.gpr 2) (.gpr 3) .CS) s =
      (s.writeReg64 (.gpr 2) (if s.pstate.c then s.readReg64 (.gpr 2)
        else s.readReg64 (.gpr 3))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execCondSelect, ConditionHolds,
    State.readReg, State.writeReg]

theorem bcs_inst (prog : Program) (s : State) (off : Word) :
    prog.evalInst (.bCond .CS off) s =
      if s.pstate.c then s.setPC (s.pc + off) else s.advancePC := rfl

theorem cbnz_inst (prog : Program) (s : State) (off : Word) :
    prog.evalInst (.cbz .W64 true (.gpr 3) off) s =
      if s.readReg64 (.gpr 3) = 0 then s.advancePC else s.setPC (s.pc + off) := by
  simp [Program.evalInst, execInstWithSvc, State.readReg]

theorem lsr_inst (prog : Program) (s : State) :
    prog.evalInst (.bitfield .W64 .UBFM (.gpr 3) (.gpr 2) 62 63) s =
      (s.writeReg64 (.gpr 3) (s.readReg64 (.gpr 2) >>> 62)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execBitfield, State.readReg, State.writeReg, lsr62]

theorem lsl_inst (prog : Program) (s : State) :
    prog.evalInst (.bitfield .W64 .UBFM (.gpr 2) (.gpr 2) 62 61) s =
      (s.writeReg64 (.gpr 2) (s.readReg64 (.gpr 2) <<< 2)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execBitfield, State.readReg, State.writeReg, lsl2]

theorem mov_inst (prog : Program) (s : State) (d : BitVec 5) (value : BitVec 16) :
    prog.evalInst (.moveWide .W64 .MOVZ (.gpr d) value 0) s =
      (s.writeReg64 (.gpr d) (value.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, State.writeReg]

theorem ret_inst (prog : Program) (s : State) :
    prog.evalInst (.ret (.gpr 30)) s = s.setPC (s.readReg64 (.gpr 30)) := rfl

end Quic.PersistentCongestion.ARM64
