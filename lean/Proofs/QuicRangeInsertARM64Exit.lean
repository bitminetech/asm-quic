import Expected.QuicRangeInsertARM64Exit
import Proofs.QuicRangeInsertARM64Iteration

namespace Quic.RangeInsert.ARM64
open Arm64

private theorem loopExits (base : Word) (s : State) (cur idx : Word)
    (flags : s.pstate = compareFlags cur idx) (done : cur.toNat ≤ idx.toNat) :
    (program base).evalInst (.bCond .LS 32) s = s.setPC (s.pc + 32) := by
  by_cases same : cur = idx
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, zeroFlag, same]
  · have ne : cur.toNat ≠ idx.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
    have gt : ¬ idx.toNat ≤ cur.toNat := by omega
    simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, zeroFlag, same, gt]

private theorem storeCount (base : Word) (s : State)
    (allowed : s.mem.canWrite (w s 0 + 72) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr 3) (.Offset (.gpr 0) 72)) s =
      (s.setMem (s.mem.write64 (w s 0 + 72) (w s 3))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 0#5) + 72#64) 8 = true at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed, w]

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem exit : ExitExpected := by
  intro base s image running pc done permits
  let dest := singleton s
  let space := w s 0
  let pn := w s 2
  let count := w s 3 + 1
  let m1 := s.mem.write64 dest pn
  let m2 := m1.write64 (dest + 8) pn
  let m3 := m2.write64 (space + 72) count
  let p1 := (s.setPState (compareFlags (w s 5) (w s 1))).setPC (base + 60)
  let p2 := p1.setPC (base + 92)
  let p3 := regAt p2 6 dest (base + 96)
  let p4 := memAt p3 m1 (base + 100)
  let p5 := memAt p4 m2 (base + 104)
  let p6 := regAt p5 3 count (base + 108)
  let p7 := memAt p6 m3 (base + 112)
  let p8 := regAt p7 0 0 (base + 116)
  let t := p8.setPC (w s 30)
  obtain ⟨writeLo, disjointLo⟩ := permits dest (by simp [dest])
  obtain ⟨writeHi, disjointHi⟩ := permits (dest + 8) (by simp [dest])
  obtain ⟨writeCount, disjointCount⟩ := permits (space + 72) (by simp [space])
  have im1 : HasImage base m1 := preserveImage64 image (fun i hi j hj => disjointLo i j hi hj) pn
  have im2 : HasImage base m2 := preserveImage64 im1 (fun i hi j hj => disjointHi i j hi hj) pn
  have im3 : HasImage base m3 := preserveImage64 im2 (fun i hi j hj => disjointCount i j hi hj) count
  refine ⟨t, ?_, rfl, running, rfl, rfl, ?_, ?_⟩
  · refine nextTraceAt ⟨14, by decide⟩ image running pc (t := p1) rfl ?_ ?_
    · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 1) .LSL 0) s = _
      simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, p1, w,
        State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPState,
        State.setPC, pc, BitVec.add_assoc]
    refine nextTraceAt ⟨15, by decide⟩ image running rfl (t := p2) rfl ?_ ?_
    · change (program base).evalInst (.bCond .LS 32) p1 = _
      rw [loopExits base p1 (w s 5) (w s 1) rfl done]
      simp [p1, p2, State.setPC, BitVec.add_assoc]
    refine nextTraceAt ⟨23, by decide⟩ image running rfl (t := p3) rfl ?_ ?_
    · change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 6) (.gpr 4) (.gpr 1) .LSL 4) p2 = _
      simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, noCarryAdd, p1, p2, p3,
        dest, singleton, regAt, w, State.readReg, State.writeReg, State.advancePC, State.setPC,
        State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨24, by decide⟩ image running rfl (t := p4) (by
      simp [observe, p3, dest, regAt, w, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.str .X64 (.gpr 2) (.Offset (.gpr 6) 0)) p3 = _
      have ok : p3.mem.canWrite (w p3 6 + 0) 8 = true := by
        simpa [p3, p2, p1, regAt, w, State.readReg64, State.writeReg64, RegFile.read,
          RegFile.write, State.setPC, State.setPState, dest] using writeLo
      rw [storeScaled base p3 2 0 ok]
      simp [p1, p2, p3, p4, m1, pn, regAt, memAt, w, State.setMem, State.setPState,
        State.advancePC, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨25, by decide⟩ im1 running rfl (t := p5) (by
      simp [observe, p3, p4, dest, regAt, memAt, w, State.setMem, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.str .X64 (.gpr 2) (.Offset (.gpr 6) 8)) p4 = _
      have ok : p4.mem.canWrite (w p4 6 + 8) 8 = true := by
        simpa [p4, p3, regAt, memAt, w, State.readReg64, State.writeReg64, State.setMem, RegFile.read,
          RegFile.write, State.setPC, dest, m1, write64_canWrite] using writeHi
      rw [storeScaled base p4 2 8 ok]
      simp [p1, p2, p3, p4, p5, m2, pn, regAt, memAt, w, State.setMem, State.setPState,
        State.advancePC, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨26, by decide⟩ im2 running rfl (t := p6) rfl ?_ ?_
    · change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 3) (.gpr 3) 1 false) p5 = _
      simp [Program.evalInst, execInstWithSvc, evalAddSub, noCarryAdd, count, p1, p2, p3, p4, p5, p6,
        regAt, memAt, w, State.setMem, State.setPState, State.readReg, State.writeReg, State.advancePC,
        State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨27, by decide⟩ im2 running rfl (t := p7) (by
      simp [observe, p1, p2, p3, p4, p5, p6, space, regAt, memAt, w, State.setPState, State.setMem,
        State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.str .X64 (.gpr 3) (.Offset (.gpr 0) 72)) p6 = _
      have ok : p6.mem.canWrite (w p6 0 + 72) 8 = true := by
        simpa [p1, p2, p3, p4, p5, p6, regAt, memAt, w, State.readReg64, State.writeReg64, State.setMem,
          State.setPState, RegFile.read, RegFile.write, State.setPC, space, m1, m2, write64_canWrite] using writeCount
      rw [storeCount base p6 ok]
      simp [p1, p2, p3, p4, p5, p6, p7, m3, space, regAt, memAt, w, State.setMem, State.setPState,
        State.advancePC, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨28, by decide⟩ im3 running rfl (t := p8) rfl ?_ ?_
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) p7 = _
      simp [Program.evalInst, execInstWithSvc, p7, p8, memAt, regAt, State.advancePC,
        State.setPC, State.writeReg, State.writeReg64, BitVec.add_assoc]
    refine nextTraceAt ⟨29, by decide⟩ im3 running rfl (t := t) rfl ?_ (.nil _)
    change p8.setPC (w p8 30) = _
    simp [t, p1, p2, p3, p4, p5, p6, p7, p8, regAt, memAt, w, State.setMem, State.setPState,
      State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [t, p8, regAt, w, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · intro r r0 r3 r6
    change r ≠ 0#5 at r0
    change r ≠ 3#5 at r3
    change r ≠ 6#5 at r6
    simp [t, p1, p2, p3, p4, p5, p6, p7, p8, regAt, memAt, State.setMem, State.setPState,
      State.setPC, State.writeReg64, RegFile.read, RegFile.write, r0, r3, r6]

end Quic.RangeInsert.ARM64
