import Expected.QuicRangesRemoveARM64Trace
import Proofs.QuicRangesRemoveARM64Iteration

namespace Quic.RangesRemove.ARM64
open Arm64

private theorem takeExit (base : Word) (s : State) (a b : Word)
    (flags : s.pstate = compareFlags a b) (ge : b.toNat ≤ a.toNat) :
    (program base).evalInst (.bCond .CS 24) s = s.setPC (s.pc + 24) := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, ge]

private theorem decrement (base : Word) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUB (.gpr 4) (.gpr 4) 1 false) s =
      (s.writeReg64 (.gpr 4) (w s 4 - 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg, w]
  have result := subCarry (s.readReg64 (.gpr 4)) 1
  change (AddWithCarry64 (s.readReg64 (.gpr 4#5)) 18446744073709551614#64 true).1 = s.readReg64 (.gpr 4#5) - 1#64 at result
  rw [result]

private theorem byteStore (base : Word) (s : State)
    (allowed : s.mem.canWrite (w s 0) 1 = true) :
    (program base).evalInst (.str .B8 (.gpr 4) (.Offset (.gpr 0) 0)) s =
      (s.setMem (s.mem.write8 (w s 0) ((w s 4).setWidth 8))).advancePC := by
  change s.mem.canWrite (s.regs.read 0#5) 1 = true at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, w, State.readReg64, allowed]

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem exit_framed :
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base + 28 →
    (s.readReg64 (.gpr 4)).toNat ≤ (s.readReg64 (.gpr 2) + 1).toNat →
    s.mem.canWrite (s.readReg64 (.gpr 0)) 1 = true →
    (∀ j, j < 84 →
      s.readReg64 (.gpr 0) ≠ base + BitVec.ofNat 64 j) →
    ∃ t, stableState t = stableState s ∧ Traced base (exitTrace base (s.readReg64 (.gpr 0))) s t ∧ t.readReg64 (.gpr 0) = 0 ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = s.mem.write8 (s.readReg64 (.gpr 0)) ((s.readReg64 (.gpr 4) - 1).setWidth 8) ∧
      (∀ reg : BitVec 5, reg ≠ 0 → reg ≠ 4 → reg ≠ 6 → t.regs.read reg = s.regs.read reg) := by
  intro base s image running pc done writable apart
  let next := w s 2 + 1
  let dec := w s 4 - 1
  let p1 := regAt s 6 next (base + 32)
  let p2 := (p1.setPState (compareFlags next (w s 4))).setPC (base + 36)
  let p3 := p2.setPC (base + 60)
  let p4 := regAt p3 4 dec (base + 64)
  let m := s.mem.write8 (w s 0) (dec.setWidth 8)
  let p5 := memAt p4 m (base + 68)
  let p6 := regAt p5 0 0 (base + 72)
  let t := p6.setPC (w s 30)
  have im : HasImage base m := preserveImage image apart (dec.setWidth 8)
  refine ⟨t, rfl, ?_, ?_, rfl, running, rfl, rfl, ?_⟩
  · refine nextTraceAt ⟨7, by decide⟩ image running pc (t := p1) rfl ?_ ?_
    · change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 6) (.gpr 2) 1 false) s = _
      rw [increment]
      simp [State.advancePC, State.setPC, State.writeReg64, regAt, p1, next, w, pc, BitVec.add_assoc]
    refine nextTraceAt ⟨8, by decide⟩ image running rfl (t := p2) rfl ?_ ?_
    · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 4) .LSL 0) p1 = _
      rw [compare]
      simp [p1, p2, regAt, w, State.advancePC, State.setPC, State.setPState,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨9, by decide⟩ image running rfl (t := p3) rfl ?_ ?_
    · change (program base).evalInst (.bCond .CS 24) p2 = _
      rw [takeExit base p2 next (w s 4) rfl done]
      simp [p3, p2, State.setPC, BitVec.add_assoc]
    refine nextTraceAt ⟨15, by decide⟩ image running rfl (t := p4) rfl ?_ ?_
    · change (program base).evalInst (.addSubImm .W64 .SUB (.gpr 4) (.gpr 4) 1 false) p3 = _
      rw [decrement]
      simp [p1, p2, p3, p4, dec, regAt, w, State.advancePC, State.setPC, State.setPState,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨16, by decide⟩ image running rfl (t := p5) (by simp [observe, p4, p3, p2, p1, regAt, State.setPC, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.str .B8 (.gpr 4) (.Offset (.gpr 0) 0)) p4 = _
      have ok : p4.mem.canWrite (w p4 0) 1 = true := by
        simpa [w, p4, p3, p2, p1, regAt, State.setPC, State.setPState, State.readReg64,
          State.writeReg64, RegFile.read, RegFile.write] using writable
      rw [byteStore base p4 ok]
      simp [p1, p2, p3, p4, p5, m, regAt, memAt, w, State.advancePC, State.setPC,
        State.setPState, State.setMem, State.readReg64, State.writeReg64, RegFile.read,
        RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨17, by decide⟩ im running rfl (t := p6) rfl ?_ ?_
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) p5 = _
      rw [setStatusExec]
      simp [p5, p6, memAt, regAt, State.setPC, State.setMem, State.advancePC,
        State.writeReg64, BitVec.add_assoc]
    refine nextTraceAt ⟨18, by decide⟩ im running rfl (t := t) rfl ?_ (.nil _)
    change (program base).evalInst (.ret (.gpr 30)) p6 = _
    rw [returnExec]
    simp [p1, p2, p3, p4, p5, p6, regAt, memAt, t, w, State.setPC, State.setMem,
      State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [t, p6, regAt, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  · intro reg a b c
    change reg ≠ 0#5 at a
    change reg ≠ 4#5 at b
    change reg ≠ 6#5 at c
    simp [t, p6, p5, p4, p3, p2, p1, regAt, memAt, State.setPC, State.setMem,
      State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, a, b, c]

theorem exit_traced : ExitTraceExpected := by
  intro base s image live pc done writable apart
  obtain ⟨t, _, rest⟩ := exit_framed base s image live pc done writable apart
  exact ⟨t, rest⟩

theorem exit : ExitExpected := by
  intro base s image live pc done writable apart
  obtain ⟨t, trace, code, target, running, sp, mem, regs⟩ :=
    exit_traced base s image live pc done writable apart
  exact ⟨t, traced_steps trace, code, target, running, sp, mem, regs⟩

end Quic.RangesRemove.ARM64
