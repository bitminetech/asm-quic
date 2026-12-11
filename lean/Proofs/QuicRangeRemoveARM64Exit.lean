import Expected.QuicRangeRemoveARM64Trace
import Proofs.QuicRangeRemoveARM64Iteration

namespace Quic.RangeRemove.ARM64
open Arm64

private theorem takeExit (base : Word) (s : State) (a b : Word)
    (flags : s.pstate = compareFlags a b) (ge : b.toNat ≤ a.toNat) :
    (program base).evalInst (.bCond .CS 32) s = s.setPC (s.pc + 32) := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, ge]

private theorem decrement (base : Word) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) s =
      (s.writeReg64 (.gpr 2) (w s 2 - 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg, w]
  have result := subCarry (s.readReg64 (.gpr 2)) 1
  change (AddWithCarry64 (s.readReg64 (.gpr 2#5)) 18446744073709551614#64 true).1 = s.readReg64 (.gpr 2#5) - 1#64 at result
  rw [result]

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem exit_traced : ExitTraceExpected := by
  intro base s image running pc done writable apart
  let next := w s 1 + 1
  let dec := w s 2 - 1
  let p1 := regAt s 4 next (base + 32)
  let p2 := (p1.setPState (compareFlags next (w s 2))).setPC (base + 36)
  let p3 := p2.setPC (base + 68)
  let p4 := regAt p3 2 dec (base + 72)
  let m := s.mem.write64 (w s 0 + 72) dec
  let p5 := memAt p4 m (base + 76)
  let p6 := regAt p5 0 0 (base + 80)
  let t := p6.setPC (w s 30)
  have im : HasImage base m := preserveImage64 image apart dec
  refine ⟨t, ?_, ?_, rfl, running, rfl, rfl, ?_⟩
  · refine nextTraceAt ⟨7, by decide⟩ image running pc (t := p1) rfl ?_ ?_
    · change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 4) (.gpr 1) 1 false) s = _
      rw [increment]
      simp [State.advancePC, State.setPC, State.writeReg64, regAt, p1, next, w, pc, BitVec.add_assoc]
    refine nextTraceAt ⟨8, by decide⟩ image running rfl (t := p2) rfl ?_ ?_
    · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 2) .LSL 0) p1 = _
      rw [compare]
      simp [p1, p2, regAt, w, State.advancePC, State.setPC, State.setPState,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨9, by decide⟩ image running rfl (t := p3) rfl ?_ ?_
    · change (program base).evalInst (.bCond .CS 32) p2 = _
      rw [takeExit base p2 next (w s 2) rfl done]
      simp [p3, p2, State.setPC, BitVec.add_assoc]
    refine nextTraceAt ⟨17, by decide⟩ image running rfl (t := p4) rfl ?_ ?_
    · change (program base).evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) p3 = _
      rw [decrement]
      simp [p1, p2, p3, p4, dec, regAt, w, State.advancePC, State.setPC, State.setPState,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨18, by decide⟩ image running rfl (t := p5) (by simp [observe, p4, p3, p2, p1, regAt, State.setPC, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.str .X64 (.gpr 2) (.Offset (.gpr 0) 72)) p4 = _
      have ok : p4.mem.canWrite (w p4 0 + 72) 8 = true := by
        simpa [w, p4, p3, p2, p1, regAt, State.setPC, State.setPState, State.readReg64,
          State.writeReg64, RegFile.read, RegFile.write] using writable
      rw [wordStore base p4 2 0 72 ok]
      simp [p1, p2, p3, p4, p5, m, regAt, memAt, w, State.advancePC, State.setPC,
        State.setPState, State.setMem, State.readReg64, State.writeReg64, RegFile.read,
        RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨19, by decide⟩ im running rfl (t := p6) rfl ?_ ?_
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) p5 = _
      rw [setStatusExec]
      simp [p5, p6, memAt, regAt, State.setPC, State.setMem, State.advancePC,
        State.writeReg64, BitVec.add_assoc]
    refine nextTraceAt ⟨20, by decide⟩ im running rfl (t := t) rfl ?_ (.nil _)
    change (program base).evalInst (.ret (.gpr 30)) p6 = _
    rw [returnExec]
    simp [p1, p2, p3, p4, p5, p6, regAt, memAt, t, w, State.setPC, State.setMem,
      State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [t, p6, regAt, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  · intro reg a b c
    change reg ≠ 0#5 at a
    change reg ≠ 2#5 at b
    change reg ≠ 4#5 at c
    simp [t, p6, p5, p4, p3, p2, p1, regAt, memAt, State.setPC, State.setMem,
      State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, a, b, c]

theorem exit : ExitExpected := by
  intro base s image live pc done writable apart
  obtain ⟨t, trace, code, target, running, sp, mem, regs⟩ :=
    exit_traced base s image live pc done writable apart
  exact ⟨t, traced_steps trace, code, target, running, sp, mem, regs⟩

end Quic.RangeRemove.ARM64
