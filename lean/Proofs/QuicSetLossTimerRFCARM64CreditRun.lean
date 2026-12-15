import Expected.QuicSetLossTimerRFCARM64CreditRun
import Proofs.QuicSetLossTimerRFCARM64Fetch
import Proofs.QuicSetLossTimerRFCARM64CreditBranch
import Proofs.QuicRd8ARM64

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.SetLossTimer.ARM64 (observe)
set_option maxRecDepth 5000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

theorem creditRun : CreditRunExpected := by
  intro base s image running pc rxRead txRead
  let rx := s.mem.read64 (ptr s 19 + receiveOffset)
  let tx := s.mem.read64 (ptr s 19 + transmitOffset)
  let low := rx * 3
  let high := (((rx.zeroExtend 128) * 3) >>> 64).truncate 64
  let added := AddWithCarry64 tx 1200 false
  let neededHigh : Word := if added.2.c then 1 else 0
  let cmp := (AddWithCarry64 low (~~~added.1) true).2
  let highCMP := (AddWithCarry64 high (~~~neededHigh) cmp.c).2
  let a := (s.writeReg64 (.gpr 9) rx).setPC (addr base 31)
  let b := (a.writeReg64 (.gpr 10) 3).setPC (addr base 32)
  let c := (b.writeReg64 (.gpr 11) low).setPC (addr base 33)
  let d := (c.writeReg64 (.gpr 12) high).setPC (addr base 34)
  let e := (d.writeReg64 (.gpr 10) tx).setPC (addr base 35)
  let f := ((e.writeReg64 (.gpr 10) added.1).setPState added.2).setPC (addr base 36)
  let g := (f.writeReg64 (.gpr 13) neededHigh).setPC (addr base 37)
  let h := (g.setPState cmp).setPC (addr base 38)
  let j := (h.setPState highCMP).setPC (addr base 39)
  let t := j.setPC (addr base (if 3 * rx.toNat < tx.toNat + datagramSize then 107 else 40))
  refine ⟨t, ?_, rfl, running, rfl, rfl, ?_⟩
  · refine fetchedAt ⟨30, by decide⟩ image running pc
      (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 0x930))
      (by decide +kernel) ?_ (t := a) ?_ ?_
    · simp [observe, Quic.PTOPeriod.ARM64.observe, pc, receiveOffset, ptr]
    · rw [show (program base).evalInst _ s = (Quic.Rd8.ARM64.program base).evalInst _ s from rfl]
      rw [Quic.Rd8.ARM64.wordLoad base s 9 19 0x930 rxRead]
      simp [a, rx, receiveOffset, ptr, pc, State.writeReg64, State.advancePC,
        State.setPC, addr, BitVec.add_assoc]
    refine fetchedAt ⟨31, by decide⟩ image running rfl
      (i := .moveWide .W64 .MOVZ (.gpr 10) 3 0)
      (by decide +kernel) rfl (t := b) ?_ ?_
    · simp [a, b, Program.evalInst, execInstWithSvc, State.writeReg, State.writeReg64, State.advancePC,
        State.setPC, addr, BitVec.add_assoc]
    refine fetchedAt ⟨32, by decide⟩ image running rfl
      (i := .dataProc3 .W64 .MADD (.gpr 11) (.gpr 9) (.gpr 10) .xzr)
      (by decide +kernel) rfl (t := c) ?_ ?_
    · simp [a, b, c, low, Program.evalInst, execInstWithSvc, State.writeReg,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.advancePC,
        State.setPC, addr, BitVec.add_assoc, BitVec.mul_comm]
    refine fetchedAt ⟨33, by decide⟩ image running rfl
      (i := .dataProc3 .W64 .UMULH (.gpr 12) (.gpr 9) (.gpr 10) .xzr)
      (by decide +kernel) rfl (t := d) ?_ ?_
    · simp [a, b, c, d, high, Program.evalInst, execInstWithSvc, State.writeReg,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.advancePC,
        State.setPC, addr, BitVec.add_assoc, BitVec.mul_comm]
    have dConn : d.readReg64 (.gpr 19) = ptr s 19 := by
      simp [d, c, b, a, ptr, State.writeReg64, State.setPC, State.readReg64, RegFile.read, RegFile.write]
    have readTX : d.mem.canRead (d.readReg64 (.gpr 19) + 0x938) 8 = true := by
      rw [dConn]
      exact txRead
    refine fetchedAt ⟨34, by decide⟩ image running rfl
      (i := .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 0x938))
      (by decide +kernel) ?_ (t := e) ?_ ?_
    · change (addr base 34, [(d.readReg64 (.gpr 19) + 0x938, 8)], []) = _
      rw [dConn]
      rfl
    · rw [show (program base).evalInst _ d = (Quic.Rd8.ARM64.program base).evalInst _ d from rfl]
      rw [Quic.Rd8.ARM64.wordLoad base d 10 19 0x938 readTX, dConn]
      simp [e, d, c, b, a, tx, transmitOffset, State.writeReg64, State.advancePC,
        State.setPC, addr, BitVec.add_assoc]
    refine fetchedAt ⟨35, by decide⟩ image running rfl
      (i := .addSubImm .W64 .ADDS (.gpr 10) (.gpr 10) 1200 false)
      (by decide +kernel) rfl (t := f) ?_ ?_
    · simp [e, f, added, Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
        State.readReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
        State.advancePC, State.setPC, State.setPState, addr, BitVec.add_assoc]
    refine fetchedAt ⟨36, by decide⟩ image running rfl
      (i := .condSelect .W64 .CSINC (.gpr 13) .xzr .xzr .CC)
      (by decide +kernel) rfl (t := g) ?_ ?_
    · have choice : (if added.2.c = false then (0 : Word) else 1) = neededHigh := by
        split <;> simp_all [neededHigh]
      simp [f, g, Program.evalInst, execInstWithSvc, ConditionHolds, State.readReg,
        State.readReg64, State.writeReg, State.writeReg64, RegFile.read, State.advancePC, State.setPC,
        State.setPState, addr, BitVec.add_assoc, choice]
      exact congrArg ((e.regs.write (10#5) added.fst).write (13#5)) choice
    refine fetchedAt ⟨37, by decide⟩ image running rfl
      (i := .addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 10) .LSL 0)
      (by decide +kernel) rfl (t := h) ?_ ?_
    · simp [g, f, e, d, c, h, cmp, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal,
        shift64, State.readReg, State.readReg64, State.writeReg, State.writeReg64, RegFile.read,
        RegFile.write, State.advancePC, State.setPC, State.setPState, addr, BitVec.add_assoc]
    refine fetchedAt ⟨38, by decide⟩ image running rfl
      (i := .addSubCarry .W64 .SUBS .xzr (.gpr 12) (.gpr 13))
      (by decide +kernel) rfl (t := j) ?_ ?_
    · simp [h, g, f, e, d, j, highCMP, Program.evalInst, execInstWithSvc, evalAddSub,
        State.readReg, State.readReg64, State.writeReg, State.writeReg64, RegFile.read,
        RegFile.write, State.advancePC, State.setPC, State.setPState, addr, BitVec.add_assoc]
    refine fetchedAt ⟨39, by decide⟩ image running rfl
      (i := .bCond .CC 272) (by decide +kernel) rfl (t := t) ?_ (.done _)
    have key : ConditionHolds .CC j.pstate =
        decide (3 * rx.toNat < tx.toNat + datagramSize) := creditBranch rx tx
    simp only [Program.evalInst, execInstWithSvc, key, decide_eq_true_eq]
    split <;> simp [t, j, h, State.advancePC, State.setPC, State.setPState, addr, BitVec.add_assoc, *]
  · intro reg preserved
    have n9 : reg ≠ 9#5 := by bv_omega
    have n10 : reg ≠ 10#5 := by bv_omega
    have n11 : reg ≠ 11#5 := by bv_omega
    have n12 : reg ≠ 12#5 := by bv_omega
    have n13 : reg ≠ 13#5 := by bv_omega
    simp [t, j, h, g, f, e, d, c, b, a, ptr, State.setPC, State.setPState,
      State.writeReg64, State.readReg64, RegFile.read, RegFile.write, n9, n10, n11, n12, n13]

end Quic.SetLossTimer.RFC9002.ARM64
