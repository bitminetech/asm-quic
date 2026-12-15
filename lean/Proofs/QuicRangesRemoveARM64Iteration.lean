import Expected.QuicRangesRemoveARM64Trace
import Proofs.QuicRangesRemoveARM64Fetch

namespace Quic.RangesRemove.ARM64
open Arm64

private theorem shiftedAdd (base : Word) (s : State) :
    (program base).evalInst (.addSubShift .W64 .ADD (.gpr 7) (.gpr 5) (.gpr 6) .LSL 4) s =
      (s.writeReg64 (.gpr 7) (s.readReg64 (.gpr 5) +
        (s.readReg64 (.gpr 6) <<< (4 : Nat)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, noCarryAdd]

theorem increment (base : Word) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD (.gpr 6) (.gpr 2) 1 false) s =
      (s.writeReg64 (.gpr 6) (s.readReg64 (.gpr 2) + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
    noCarryAdd]

theorem compare (base : Word) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 4) .LSL 0) s =
      (s.setPState (compareFlags (s.readReg64 (.gpr 6)) (s.readReg64 (.gpr 4)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, compareFlags, State.writeReg64]

private theorem skipExit (base : Word) (s : State) (a b : Word)
    (flags : s.pstate = compareFlags a b) (lt : a.toNat < b.toNat) :
    (program base).evalInst (.bCond .CS 24) s = s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry,
    Nat.not_le_of_gt lt]

theorem pairLoad (base : Word) (s : State) (a b p : BitVec 5)
    (first : s.mem.canRead (s.readReg64 (.gpr p)) 8 = true)
    (second : s.mem.canRead (s.readReg64 (.gpr p) + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr p) 0)) s =
      ((s.writeReg64 (.gpr a) (s.mem.read64 (s.readReg64 (.gpr p)))).writeReg64 (.gpr b)
        (s.mem.read64 (s.readReg64 (.gpr p) + 8))).advancePC := by
  simp [State.readReg64] at first second
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, MemWidth.bytes, State.readReg64,
    first, second, State.writeReg]

private theorem pairStore (base : Word) (s : State)
    (first : s.mem.canWrite (s.readReg64 (.gpr 7) - 16) 8 = true)
    (second : s.mem.canWrite (s.readReg64 (.gpr 7) - 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 3) (.gpr 8) (.Offset (.gpr 7) (-16))) s =
      (s.setMem ((s.mem.write64 (s.readReg64 (.gpr 7) - 16) (s.readReg64 (.gpr 3))).write64
        (s.readReg64 (.gpr 7) - 8) (s.readReg64 (.gpr 8)))).advancePC := by
  change s.mem.canWrite (s.regs.read 7#5 - 16#64) 8 = true at first
  change s.mem.canWrite (s.regs.read 7#5 - 8#64) 8 = true at second
  have k : s.regs.read 7#5 - 16#64 + 8#64 = s.regs.read 7#5 - 8#64 := by bv_omega
  have lo : s.regs.read 7#5 + 18446744073709551600#64 = s.regs.read 7#5 - 16#64 := by bv_omega
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, Memory.writeSized, MemWidth.bytes, State.readReg64, lo]
  rw [k, first, second]
  rfl

private theorem moveCursor (base : Word) (s : State) :
    (program base).evalInst (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 6) .LSL 0) s =
      (s.writeReg64 (.gpr 2) (s.readReg64 (.gpr 6))).advancePC := by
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

def stableState (s : State) := s.vregs

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem iteration_framed :
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base + 28 →
    (s.readReg64 (.gpr 2) + 1).toNat < (s.readReg64 (.gpr 4)).toNat →
    ShiftAvailable s → DisjointCode base s →
    ∃ t, stableState t = stableState s ∧ Traced base (iterationTrace base (rangeSource s)) s t ∧
      t.pc = base + 28 ∧ t.status = .Running ∧ t.mem = shiftedRAM s ∧
      t.sp = s.sp ∧ t.readReg64 (.gpr 2) = s.readReg64 (.gpr 2) + 1 ∧
      (∀ reg : BitVec 5, reg ≠ 2 → reg ≠ 6 → reg ≠ 7 → reg ≠ 3 → reg ≠ 8 →
        t.regs.read reg = s.regs.read reg) := by
  intro base s image running pc more permits apart
  let next := w s 2 + 1
  let src := rangeSource s
  let first := s.mem.read64 src
  let second := s.mem.read64 (src + 8)
  let m1 := s.mem.write64 (src - 16) first
  let m2 := m1.write64 (src - 8) second
  let p1 := regAt s 6 next (base + 32)
  let p2 := (p1.setPState (compareFlags next (w s 4))).setPC (base + 36)
  let p3 := p2.setPC (base + 40)
  let p4 := regAt p3 7 src (base + 44)
  let p5 := regAt (p4.writeReg64 (.gpr 3) first) 8 second (base + 48)
  let p6 := memAt p5 m2 (base + 52)
  let p7 := regAt p6 2 next (base + 56)
  let t := p7.setPC (base + 28)
  have im1 : HasImage base m1 := preserveImage64 image (fun i hi j hj => (apart i hi j hj).1) first
  have im2 : HasImage base m2 := preserveImage64 im1 (fun i hi j hj => (apart i hi j hj).2) second
  obtain ⟨r0, r8, w0, w8⟩ := permits
  refine ⟨t, rfl, ?_, rfl, running, rfl, rfl, ?_, ?_⟩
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
      rw [skipExit base p2 next (w s 4) rfl more]
      simp [p3, p2, State.advancePC, State.setPC, BitVec.add_assoc]
    refine nextTraceAt ⟨10, by decide⟩ image running rfl (t := p4) rfl ?_ ?_
    · change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 7) (.gpr 5) (.gpr 6) .LSL 4) p3 = _
      rw [shiftedAdd]
      simp [p1, p2, p3, p4, regAt, rangeSource, src, next, w, State.advancePC, State.setPState,
        State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    have srcReg : w p4 7 = src := by
      simp [w, p4, regAt, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
    refine nextTraceAt ⟨11, by decide⟩ image running rfl (t := p5) (by
      change event base 11 (.some (.readPair (w p4 7))) = _
      rw [srcReg]) ?_ ?_
    · change (program base).evalInst (.ldp .W64 false (.gpr 3) (.gpr 8) (.Offset (.gpr 7) 0)) p4 = _
      rw [pairLoad base p4 3 8 7 (by change p4.mem.canRead (w p4 7) 8 = true; rwa [srcReg])
        (by change p4.mem.canRead (w p4 7 + 8) 8 = true; rwa [srcReg])]
      change ((p4.writeReg64 (.gpr 3) (p4.mem.read64 (w p4 7))).writeReg64 (.gpr 8)
        (p4.mem.read64 (w p4 7 + 8))).advancePC = _
      rw [srcReg]
      simp [p5, p4, regAt, first, second, State.advancePC, State.setPC, State.writeReg64, BitVec.add_assoc]
      rfl
    have address : w p5 7 = src := by
      simp [w, p5, p4, regAt, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
    refine nextTraceAt ⟨12, by decide⟩ image running rfl (t := p6) (by
      change event base 12 (.some (.writePair (w p5 7 - 16))) = _
      rw [address]) ?_ ?_
    · change (program base).evalInst (.stp .W64 (.gpr 3) (.gpr 8) (.Offset (.gpr 7) (-16))) p5 = _
      rw [pairStore base p5 (by change p5.mem.canWrite (w p5 7 - 16) 8 = true; rwa [address])
        (by change p5.mem.canWrite (w p5 7 - 8) 8 = true; rwa [address])]
      change (p5.setMem ((p5.mem.write64 (w p5 7 - 16) (w p5 3)).write64
        (w p5 7 - 8) (w p5 8))).advancePC = _
      rw [address]
      simp [w, p5, p6, regAt, memAt, m1, m2, State.advancePC, State.setPC, State.setMem,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
      rfl
    refine nextTraceAt ⟨13, by decide⟩ im2 running rfl (t := p7) rfl ?_ ?_
    · change (program base).evalInst (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 6) .LSL 0) p6 = _
      rw [moveCursor]
      simp [p7, p6, p5, p4, p3, p2, p1, regAt, memAt, State.advancePC, State.setPState,
        State.setMem, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨14, by decide⟩ im2 running rfl (t := t) rfl ?_ (.nil _)
    change (program base).evalInst (.b (-28)) p7 = _
    simp [Program.evalInst, execInstWithSvc, p7, regAt, t, State.setPC, BitVec.add_assoc]
  · simp [t, p7, regAt, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, next, w]
  · intro reg a b c d e
    change reg ≠ 2#5 at a
    change reg ≠ 6#5 at b
    change reg ≠ 7#5 at c
    change reg ≠ 3#5 at d
    change reg ≠ 8#5 at e
    simp [t, p7, p6, p5, p4, p3, p2, p1, regAt, memAt, State.setPC, State.setMem,
      State.setPState, State.writeReg64, RegFile.read, RegFile.write, a, b, c, d, e]

theorem iteration_traced : IterationTraceExpected := by
  intro base s image live pc more perms apart
  obtain ⟨t, _, rest⟩ := iteration_framed base s image live pc more perms apart
  exact ⟨t, rest⟩

theorem iteration : IterationExpected := by
  intro base s image live pc more perms apart
  obtain ⟨t, trace, atLoop, running, mem, sp, cursor, regs⟩ :=
    iteration_traced base s image live pc more perms apart
  exact ⟨t, traced_steps trace, atLoop, running, mem, sp, cursor, regs⟩

end Quic.RangesRemove.ARM64
