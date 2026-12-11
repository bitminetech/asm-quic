import Expected.QuicRangeRemoveARM64Trace
import Proofs.QuicRangeRemoveARM64Steps

namespace Quic.RangeRemove.ARM64
open Arm64

private theorem shiftedAdd (base : Word) (s : State) :
    (program base).evalInst (.addSubShift .W64 .ADD (.gpr 5) (.gpr 3) (.gpr 4) .LSL 4) s =
      (s.writeReg64 (.gpr 5) (s.readReg64 (.gpr 3) +
        (s.readReg64 (.gpr 4) <<< (4 : Nat)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, noCarryAdd]

theorem increment (base : Word) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD (.gpr 4) (.gpr 1) 1 false) s =
      (s.writeReg64 (.gpr 4) (s.readReg64 (.gpr 1) + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
    noCarryAdd]

theorem compare (base : Word) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 2) .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 (.gpr 4)) (s.readReg64 (.gpr 2)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, compareFlags, State.writeReg64]

private theorem skipExit (base : Word) (s : State) (a b : Word)
    (flags : s.pstate = compareFlags a b) (lt : a.toNat < b.toNat) :
    (program base).evalInst (.bCond .CS 32) s = s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry,
    Nat.not_le_of_gt lt]

private theorem unscaledStore (base : Word) (s : State) (d : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr 5) + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.UnscaledOffset (.gpr 5) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr 5) + off) (s.readReg64 (.gpr d)))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 5#5) + off) 8 = true at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]

private theorem moveCursor (base : Word) (s : State) :
    (program base).evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 4) .LSL 0) s =
      (s.writeReg64 (.gpr 1) (s.readReg64 (.gpr 4))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalShift, State.readReg,
    State.readReg64, State.writeReg, evalLogical, shiftVal, shift64]

def w (s : State) (r : BitVec 5) := s.readReg64 (.gpr r)
def regAt (s : State) (r : BitVec 5) (val pc : Word) := (s.writeReg64 (.gpr r) val).setPC pc
def memAt (s : State) (mem : Memory) (pc : Word) := (s.setMem mem).setPC pc

theorem nextAt {base : Word} {s t u : State} {n : Nat} (site : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site.val))
    (result : (program base).evalInst (instructions[site.val]'(by exact site.isLt)) s = t)
    (rest : CountedSteps (program base) n t u) : CountedSteps (program base) (n + 1) s u :=
  CountedSteps.next (result ▸ step_instruction loaded running site pc) rest

theorem nextTraceAt {base : Word} {s t u : State} {e : Event} {es : List Event}
    (site : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4*site.val)) (seen : observe base s site.val = e)
    (result : (program base).evalInst (instructions[site.val]'(by exact site.isLt)) s = t)
    (rest : Traced base es t u) : Traced base (e::es) s u :=
  Traced.next pc seen (result ▸ step_instruction loaded running site pc) rest

theorem traced_steps {base : Word} {es : List Event} {s t : State}
    (trace : Traced base es s t) : CountedSteps (program base) es.length s t := by
  induction trace with
  | nil => exact .zero _
  | next _ _ step _ ih => exact .next step ih

theorem appendTrace {base : Word} {es fs : List Event} {s t u : State}
    (first : Traced base es s t) (rest : Traced base fs t u) : Traced base (es++fs) s u := by
  induction first with
  | nil => exact rest
  | next pc seen step _ ih => exact Traced.next pc seen step (ih rest)

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem iteration_traced : IterationTraceExpected := by
  intro base s image running pc more permits apart
  let next := w s 1 + 1
  let src := rangeSource s
  let first := s.mem.read64 src
  let second := s.mem.read64 (src + 8)
  let m1 := s.mem.write64 (src - 16) first
  let m2 := m1.write64 (src - 8) second
  let p1 := regAt s 4 next (base + 32)
  let p2 := (p1.setPState (compareFlags next (w s 2))).setPC (base + 36)
  let p3 := p2.setPC (base + 40)
  let p4 := regAt p3 5 src (base + 44)
  let p5 := regAt p4 6 first (base + 48)
  let p6 := regAt p5 7 second (base + 52)
  let p7 := memAt p6 m1 (base + 56)
  let p8 := memAt p7 m2 (base + 60)
  let p9 := regAt p8 1 next (base + 64)
  let t := p9.setPC (base + 28)
  have im1 : HasImage base m1 := preserveImage64 image (fun i hi j hj => (apart i hi j hj).1) first
  have im2 : HasImage base m2 := preserveImage64 im1 (fun i hi j hj => (apart i hi j hj).2) second
  obtain ⟨r0, r8, w0, w8⟩ := permits
  refine ⟨t, ?_, rfl, running, rfl, rfl, ?_, ?_⟩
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
      rw [skipExit base p2 next (w s 2) rfl more]
      simp [p3, p2, State.advancePC, State.setPC, BitVec.add_assoc]
    refine nextTraceAt ⟨10, by decide⟩ image running rfl (t := p4) rfl ?_ ?_
    · change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 5) (.gpr 3) (.gpr 4) .LSL 4) p3 = _
      rw [shiftedAdd]
      simp [p1, p2, p3, p4, regAt, rangeSource, src, next, w, State.advancePC, State.setPState,
        State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨11, by decide⟩ image running rfl (t := p5) (by simp [observe, src, State.setPC, p4, regAt, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 6) (.Offset (.gpr 5) 0)) p4 = _
      have ok : p4.mem.canRead (w p4 5 + 0) 8 = true := by simpa [w, p4, regAt, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_zero, src] using r0
      rw [wordLoad base p4 6 5 0 ok]
      simp [p5, p4, regAt, first, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, BitVec.add_assoc]
      rfl
    refine nextTraceAt ⟨12, by decide⟩ image running rfl (t := p6) (by simp [observe, src, State.setPC, p5, p4, regAt, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 5) 8)) p5 = _
      have ok : p5.mem.canRead (w p5 5 + 8) 8 = true := by simpa [w, p5, p4, regAt, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, src] using r8
      rw [wordLoad base p5 7 5 8 ok]
      simp [p6, p5, p4, regAt, second, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, BitVec.add_assoc]
      rfl
    refine nextTraceAt ⟨13, by decide⟩ image running rfl (t := p7) (by simp [observe, src, State.setPC, p6, p5, p4, regAt, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.str .X64 (.gpr 6) (.UnscaledOffset (.gpr 5) (-16))) p6 = _
      have ok : p6.mem.canWrite (w p6 5 + -16) 8 = true := by
        simpa [w, p6, p5, p4, regAt, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
          src, BitVec.sub_eq_add_neg] using w0
      rw [unscaledStore base p6 6 (-16) ok]
      simp [p7, p6, p5, p4, regAt, memAt, m1, State.advancePC, State.setMem, State.setPC,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, BitVec.sub_eq_add_neg]
      rfl
    refine nextTraceAt ⟨14, by decide⟩ im1 running rfl (t := p8) (by simp [observe, src, State.setPC, p7, p6, p5, p4, memAt, State.setMem, State.setPC, regAt, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.str .X64 (.gpr 7) (.UnscaledOffset (.gpr 5) (-8))) p7 = _
      have ok : p7.mem.canWrite (w p7 5 + -8) 8 = true := by
        simpa [w, p7, p6, p5, p4, regAt, memAt, m1, first, src, State.readReg64, State.writeReg64,
          State.setPC, State.setMem, RegFile.read, RegFile.write, BitVec.sub_eq_add_neg] using w8
      rw [unscaledStore base p7 7 (-8) ok]
      simp [p8, p7, p6, p5, p4, regAt, memAt, m2, State.advancePC, State.setMem, State.setPC,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    refine nextTraceAt ⟨15, by decide⟩ im2 running rfl (t := p9) rfl ?_ ?_
    · change (program base).evalInst (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 4) .LSL 0) p8 = _
      rw [moveCursor]
      simp [p9, p8, p7, p6, p5, p4, p3, p2, p1, regAt, memAt, State.advancePC, State.setPState,
        State.setMem, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨16, by decide⟩ im2 running rfl (t := t) rfl ?_ (.nil _)
    change (program base).evalInst (.b (-36)) p9 = _
    simp [Program.evalInst, execInstWithSvc, p9, regAt, t, State.setPC, BitVec.add_assoc]
  · simp [t, p9, regAt, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, next, w]
  · intro reg a b c d e
    change reg ≠ 1#5 at a
    change reg ≠ 4#5 at b
    change reg ≠ 5#5 at c
    change reg ≠ 6#5 at d
    change reg ≠ 7#5 at e
    simp [t, p9, p8, p7, p6, p5, p4, p3, p2, p1, regAt, memAt, State.setPC, State.setMem,
      State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, a, b, c, d, e]

theorem iteration : IterationExpected := by
  intro base s image live pc more perms apart
  obtain ⟨t, trace, atLoop, running, mem, sp, cursor, regs⟩ :=
    iteration_traced base s image live pc more perms apart
  exact ⟨t, traced_steps trace, atLoop, running, mem, sp, cursor, regs⟩

end Quic.RangeRemove.ARM64
