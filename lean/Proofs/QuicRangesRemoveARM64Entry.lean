import Expected.QuicRangesRemoveARM64Trace
import Proofs.QuicRangesRemoveARM64Iteration

namespace Quic.RangesRemove.ARM64
open Arm64

private theorem zeroFlag (a b : Word) :
    (compareFlags a b).z = decide (a.toNat = b.toNat) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [subCarry]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have h' : a - b + b = b := by rw [h, BitVec.zero_add]
    rw [BitVec.sub_add_cancel] at h'
    rw [h']
  · intro h
    rw [BitVec.eq_of_toNat_eq h, BitVec.sub_self]

private theorem countBranch (base : Word) (s : State) (n cap : Word)
    (flags : s.pstate = compareFlags n cap) :
    (program base).evalInst (.bCond .HI 64) s =
      if cap.toNat < n.toNat then s.setPC (s.pc + 64) else s.advancePC := by
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, zeroFlag]
  by_cases h : cap.toNat < n.toNat
  · have a : cap.toNat ≤ n.toNat := by omega
    have b : n.toNat ≠ cap.toNat := by omega
    simp [a, b, h]
  · by_cases b : cap.toNat ≤ n.toNat
    · have same : n.toNat = cap.toNat := by omega
      simp [same]
    · simp [b, h]

private theorem indexBranch (base : Word) (s : State) (i n : Word)
    (flags : s.pstate = compareFlags i n) :
    (program base).evalInst (.bCond .CS 56) s =
      if n.toNat ≤ i.toNat then s.setPC (s.pc + 56) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry]

private theorem loadCount (base : Word) (s : State) (allowed : s.mem.canRead (w s 0) 1 = true) :
    (program base).evalInst (.ldr .W32 .B8 false (.gpr 4) (.Offset (.gpr 0) 0)) s =
      (s.writeReg64 (.gpr 4) (count s)).advancePC := by
  change s.mem.canRead (s.regs.read 0#5) 1 = true at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.writeReg,
    State.readReg64, allowed, count]

private theorem successAdd (base : Word) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD (.gpr 5) (.gpr 0) 8 false) s =
      (s.writeReg64 (.gpr 5) (w s 0 + 8)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg, w, noCarryAdd]

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem entry_framed :
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base →
    s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true →
    s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true →
    s.mem.canRead (s.readReg64 (.gpr 1) + 8) 8 = true →
    ∃ t, stableState t = stableState s ∧
      Traced base (entryTrace base s) s t ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ reg : BitVec 5, reg ≠ 0 → reg ≠ 3 → reg ≠ 2 → reg ≠ 4 → reg ≠ 5 →
        t.regs.read reg = s.regs.read reg) ∧
      (accepted s → t.pc = base + 28 ∧ t.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
        t.readReg64 (.gpr 2) = index s ∧ t.readReg64 (.gpr 4) = count s ∧
        t.readReg64 (.gpr 5) = s.readReg64 (.gpr 0) + 8) ∧
      (¬ accepted s → t.pc = s.readReg64 (.gpr 30) ∧ t.readReg64 (.gpr 0) = 2) := by
  intro base s image running pc countRead indexRead capRead
  let n := count s
  let i := index s
  let cap := capacity s
  let p1 := regAt s 4 n (base + 4)
  let p2 := regAt (p1.writeReg64 (.gpr 2) i) 3 cap (base + 8)
  let p3 := (p2.setPState (compareFlags n cap)).setPC (base + 12)
  let p4 := p3.setPC (base + 16)
  let p5 := (p4.setPState (compareFlags i n)).setPC (base + 20)
  let p6 := p5.setPC (base + 24)
  let good := regAt p6 5 (w s 0 + 8) (base + 28)
  have preload {es t} (tail : Traced base es p3 t) :
      Traced base (preloadTrace base s ++ es) s t := by
    refine nextTraceAt ⟨0, by decide⟩ image running (by simp [pc]) (t := p1) rfl ?_ ?_
    · change (program base).evalInst (.ldr .W32 .B8 false (.gpr 4) (.Offset (.gpr 0) 0)) s = _
      rw [loadCount base s countRead]
      simp [p1, regAt, n, State.setPC, State.advancePC, State.writeReg64, pc]
    refine nextTraceAt ⟨1, by decide⟩ image running rfl (t := p2) (by simp
      [observe, p1, regAt, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.ldp .W64 false (.gpr 2) (.gpr 3) (.Offset (.gpr 1) 0)) p1 = _
      have fst : p1.mem.canRead (w p1 1) 8 = true := by
        simpa [p1, w, regAt, State.setPC, State.readReg64, State.writeReg64,
          RegFile.read, RegFile.write] using indexRead
      have snd : p1.mem.canRead (w p1 1 + 8) 8 = true := by
        simpa [p1, w, regAt, State.setPC, State.readReg64, State.writeReg64,
          RegFile.read, RegFile.write] using capRead
      rw [pairLoad base p1 2 3 1 fst snd]
      simp [p1, p2, regAt, i, index, cap, capacity, State.setPC, State.advancePC,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨2, by decide⟩ image running rfl (t := p3) rfl ?_ tail
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 3) .LSL 0) p2 = _
    simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, p1, p2,
      p3, regAt, State.readReg, State.writeReg, State.setPState, State.advancePC, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have safe (ok : ¬ cap.toNat < n.toNat) {es t} (tail : Traced base es p5 t) :
      Traced base ([event base 3, event base 4] ++ es) p3 t := by
    refine nextTraceAt ⟨3, by decide⟩ image running rfl (t := p4) rfl ?_ ?_
    · change (program base).evalInst (.bCond .HI 64) p3 = _
      rw [countBranch base p3 n cap rfl, if_neg ok]
      simp [p4, p3, State.advancePC, State.setPC, BitVec.add_assoc]
    refine nextTraceAt ⟨4, by decide⟩ image running rfl (t := p5) rfl ?_ tail
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 4) .LSL 0) p4 = _
    simp [Program.evalInst, execInstWithSvc, evalAddSub, compareFlags, shiftVal, shift64, p1, p2, p3, p4, p5,
      regAt, State.readReg, State.writeReg, State.setPState, State.advancePC, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have reject (h : State) (him : HasImage base h.mem) (hlive : h.status = .Running) (hpc : h.pc = base + 76) :
      Traced base (rejectTrace base) h ((regAt h 0 2 (base + 80)).setPC (w h 30)) := by
    refine nextTraceAt ⟨19, by decide⟩ him hlive hpc (t := regAt h 0 2 (base + 80)) rfl ?_ ?_
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 2 0) h = _
      simp [Program.evalInst, execInstWithSvc, regAt, State.advancePC, State.setPC, State.writeReg,
        State.writeReg64, BitVec.add_assoc, hpc]
    refine nextTraceAt ⟨20, by decide⟩ him hlive rfl rfl ?_ (.nil _)
    change (program base).evalInst (.ret (.gpr 30)) (regAt h 0 2 (base + 80)) = _
    rw [returnExec]
    simp [w, regAt, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  by_cases badCount : cap.toNat < n.toNat
  · let q := p3.setPC (base + 76)
    let t := (regAt q 0 2 (base + 80)).setPC (w q 30)
    have run : Traced base (event base 3 :: rejectTrace base) p3 t := by
      refine nextTraceAt ⟨3, by decide⟩ image running rfl (t := q) rfl ?_ (reject q image running rfl)
      change (program base).evalInst (.bCond .HI 64) p3 = _
      rw [countBranch base p3 n cap rfl, if_pos badCount]
      simp [q, p3, State.setPC, BitVec.add_assoc]
    refine ⟨t, rfl, ?_, rfl, rfl, running, ?_, ?_, ?_⟩
    · unfold entryTrace
      rw [if_pos badCount]
      exact preload run
    · intro r a extra b c _
      change r ≠ 3#5 at extra
      change r ≠ 0#5 at a
      change r ≠ 2#5 at b
      change r ≠ 4#5 at c
      simp [t, q, p3, p2, p1, regAt, State.setPC, State.setPState, State.writeReg64,
        RegFile.read, RegFile.write, a, extra, b, c]
    · intro ok
      exact False.elim (Nat.not_lt_of_ge ok.1 badCount)
    · intro _
      simp [t, q, p3, p2, p1, w, regAt, State.setPC, State.setPState, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write]
  · by_cases badIndex : n.toNat ≤ i.toNat
    · let q := p5.setPC (base + 76)
      let t := (regAt q 0 2 (base + 80)).setPC (w q 30)
      have run : Traced base (event base 5 :: rejectTrace base) p5 t := by
        refine nextTraceAt ⟨5, by decide⟩ image running rfl (t := q) rfl ?_ (reject q image running rfl)
        change (program base).evalInst (.bCond .CS 56) p5 = _
        rw [indexBranch base p5 i n rfl, if_pos badIndex]
        simp [q, p5, State.setPC, BitVec.add_assoc]
      refine ⟨t, rfl, ?_, rfl, rfl, running, ?_, ?_, ?_⟩
      · unfold entryTrace
        rw [if_neg badCount, if_pos badIndex]
        exact preload (safe badCount run)
      · intro r a extra b c _
        change r ≠ 3#5 at extra
        change r ≠ 0#5 at a
        change r ≠ 2#5 at b
        change r ≠ 4#5 at c
        simp [t, q, p5, p4, p3, p2, p1, regAt, State.setPC, State.setPState, State.writeReg64,
          RegFile.read, RegFile.write, a, extra, b, c]
      · intro ok
        exact False.elim (Nat.not_le_of_gt ok.2 badIndex)
      · intro _
        simp [t, q, p5, p4, p3, p2, p1, w, regAt, State.setPC, State.setPState,
          State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    · have run : Traced base [event base 5, event base 6] p5 good := by
        refine nextTraceAt ⟨5, by decide⟩ image running rfl (t := p6) rfl ?_ ?_
        · change (program base).evalInst (.bCond .CS 56) p5 = _
          rw [indexBranch base p5 i n rfl, if_neg badIndex]
          simp [p6, p5, State.advancePC, State.setPC, BitVec.add_assoc]
        refine nextTraceAt ⟨6, by decide⟩ image running rfl (t := good) rfl ?_ (.nil _)
        change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 5) (.gpr 0) 8 false) p6 = _
        rw [successAdd]
        simp [good, p6, p5, p4, p3, p2, p1, w, regAt, State.advancePC, State.setPC,
          State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
      refine ⟨good, rfl, ?_, rfl, rfl, running, ?_, ?_, ?_⟩
      · unfold entryTrace
        rw [if_neg badCount, if_neg badIndex]
        exact preload (safe badCount run)
      · intro r _ extra b c d
        change r ≠ 3#5 at extra
        change r ≠ 2#5 at b
        change r ≠ 4#5 at c
        change r ≠ 5#5 at d
        simp [good, p6, p5, p4, p3, p2, p1, regAt, State.setPC, State.setPState, State.writeReg64,
          RegFile.read, RegFile.write, extra, b, c, d]
      · intro _
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
          simp [good, p6, p5, p4, p3, p2, p1, w, regAt, State.setPC, State.setPState,
            State.readReg64, State.writeReg64, RegFile.read, RegFile.write, i, n]
      · intro denied
        exact False.elim (denied ⟨Nat.le_of_not_gt badCount, Nat.lt_of_not_ge badIndex⟩)

theorem entry_traced : EntryTraceExpected := by
  intro base s image live pc countRead indexRead capRead
  obtain ⟨t, _, rest⟩ := entry_framed base s image live pc countRead indexRead capRead
  exact ⟨t, rest⟩

theorem entry : EntryExpected := by
  intro base s image live pc countRead indexRead capRead
  obtain ⟨t, trace, mem, sp, running, regs, yes, no⟩ := entry_traced base s image live pc countRead indexRead capRead
  refine ⟨t, ?_, mem, sp, running, regs, yes, no⟩
  have steps := traced_steps trace
  by_cases large : (capacity s).toNat < (count s).toNat
  · simpa [entryTrace, preloadTrace, rejectTrace, large] using steps
  · by_cases past : (count s).toNat ≤ (index s).toNat
    · simpa [entryTrace, preloadTrace, rejectTrace, large, past] using steps
    · simpa [entryTrace, preloadTrace, large, past] using steps

end Quic.RangesRemove.ARM64
