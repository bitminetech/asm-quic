import Expected.QuicRangeInsertARM64Entry
import Proofs.QuicRangeInsertARM64Iteration

namespace Quic.RangeInsert.ARM64
open Arm64

private theorem compareExec (base : Word) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (s.setPState (compareFlags (w s a) (w s b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, w,
    State.readReg, State.writeReg, compareFlags, State.writeReg64]

private theorem compareImm (base : Word) (s : State) (r : BitVec 5) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr r) 12 false) s =
      (s.setPState (compareFlags (w s r) 12)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, w,
    State.readReg, State.writeReg, compareFlags, State.writeReg64]

private theorem branchHI (base : Word) (s : State) (a b off : Word)
    (flags : s.pstate = compareFlags a b) :
    (program base).evalInst (.bCond .HI off) s =
      if b.toNat < a.toNat then s.setPC (s.pc + off) else s.advancePC := by
  by_cases equal : a = b
  · simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, zeroFlag, equal]
  · have ne : a.toNat ≠ b.toNat := fun h => equal (BitVec.eq_of_toNat_eq h)
    by_cases ordered : b.toNat < a.toNat
    · have le : b.toNat ≤ a.toNat := by omega
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, zeroFlag, equal, ordered, le]
    · have notLE : ¬ b.toNat ≤ a.toNat := by omega
      simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, zeroFlag, equal, ordered, notLE]

private theorem branchEQ (base : Word) (s : State) (a off : Word)
    (flags : s.pstate = compareFlags a 12) :
    (program base).evalInst (.bCond .EQ off) s =
      if a.toNat = 12 then s.setPC (s.pc + off) else s.advancePC := by
  have eq : a = 12#64 ↔ a.toNat = 12 :=
    ⟨by intro h; simp [h], fun h => BitVec.eq_of_toNat_eq h⟩
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, zeroFlag, eq]

private theorem branchCC (base : Word) (s : State) (a off : Word)
    (flags : s.pstate = compareFlags a 12) :
    (program base).evalInst (.bCond .CC off) s =
      if a.toNat < 12 then s.setPC (s.pc + off) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry]

private theorem loadWord (base : Word) (s : State) (d r : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (w s r + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr r) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (w s r + off))).advancePC := by
  unfold w at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, Memory.readSized, allowed, State.writeReg, w]

private theorem appendTrace {base : Word} {es fs : List Event} {s t u : State}
    (trace : Traced base es s t) (tail : Traced base fs t u) : Traced base (es ++ fs) s u := by
  induction trace with
  | nil => exact tail
  | next pc seen step _ ih => exact .next pc seen step (ih tail)

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem entry : EntryExpected := by
  intro base s image live pc readCount readIndex readPN
  let n := entryCount s
  let i := entryIndex s
  let pn := entryPN s
  let last := adjustedCount s
  let p1 := regAt s 3 n (base + 4)
  let p2 := regAt p1 1 i (base + 8)
  let p3 := (p2.setPState (compareFlags n 12)).setPC (base + 12)
  let p4 := p3.setPC (base + 16)
  let p5 := (p4.setPState (compareFlags i n)).setPC (base + 20)
  let p6 := p5.setPC (base + 24)
  let p7 := (p6.setPState (compareFlags i 12)).setPC (base + 28)
  let p8 := p7.setPC (base + 32)
  let p9 := (p8.setPState (compareFlags n 12)).setPC (base + 36)
  let p10 := p9.setPC (base + 40)
  let p11 := regAt p9 3 last (base + 44)
  let p12 := regAt p11 2 pn (base + 48)
  let p13 := regAt p12 4 (w s 0 + 80) (base + 52)
  let p14 := regAt p13 5 last (base + 56)
  have preload :
      Traced base [event base 0 (some (.read (w s 0 + 72))), event base 1 (some (.read (w s 1))),
        event base 2] s p3 := by
    refine nextTraceAt ⟨0, by decide⟩ image live (by simpa using pc) (t := p1) rfl ?_ ?_
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 72)) s = _
      rw [loadWord base s 3 0 72 readCount]
      simp [p1, regAt, n, entryCount, pc, State.advancePC, State.setPC, State.writeReg64]
    refine nextTraceAt ⟨1, by decide⟩ image live rfl (t := p2) (by
      simp [observe, p1, regAt, w, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) p1 = _
      have allowed : p1.mem.canRead (w p1 1 + 0) 8 = true := by
        simpa [p1, regAt, w, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using readIndex
      rw [loadWord base p1 1 1 0 allowed]
      simp [p1, p2, regAt, i, entryIndex, w, State.advancePC, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨2, by decide⟩ image live rfl (t := p3) rfl ?_ (.nil _)
    change (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 3) 12 false) p2 = _
    rw [compareImm]
    simp [p1, p2, p3, regAt, w, State.advancePC, State.setPState, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have countOK (good : ¬ 12 < n.toNat) :
      Traced base [event base 3, event base 4] p3 p5 := by
    refine nextTraceAt ⟨3, by decide⟩ image live rfl (t := p4) rfl ?_ ?_
    · change (program base).evalInst (.bCond .HI 108) p3 = _
      rw [branchHI base p3 n 12 108 rfl]
      simp [good, p3, p4, State.advancePC, State.setPC, BitVec.add_assoc]
    refine nextTraceAt ⟨4, by decide⟩ image live rfl (t := p5) rfl ?_ (.nil _)
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 3) .LSL 0) p4 = _
    rw [compareExec]
    simp [p1, p2, p3, p4, p5, regAt, w, State.advancePC, State.setPState, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have indexOK (good : ¬ n.toNat < i.toNat) :
      Traced base [event base 5, event base 6] p5 p7 := by
    refine nextTraceAt ⟨5, by decide⟩ image live rfl (t := p6) rfl ?_ ?_
    · change (program base).evalInst (.bCond .HI 100) p5 = _
      rw [branchHI base p5 i n 100 rfl, if_neg good]
      simp [p5, p6, State.advancePC, State.setPC, BitVec.add_assoc]
    refine nextTraceAt ⟨6, by decide⟩ image live rfl (t := p7) rfl ?_ (.nil _)
    change (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 1) 12 false) p6 = _
    rw [compareImm]
    simp [p1, p2, p3, p4, p5, p6, p7, regAt, w, State.advancePC, State.setPState, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have active (less : i.toNat ≠ 12) :
      Traced base [event base 7, event base 8] p7 p9 := by
    refine nextTraceAt ⟨7, by decide⟩ image live rfl (t := p8) rfl ?_ ?_
    · change (program base).evalInst (.bCond .EQ 84) p7 = _
      rw [branchEQ base p7 i 84 rfl, if_neg less]
      simp [p7, p8, State.advancePC, State.setPC, BitVec.add_assoc]
    refine nextTraceAt ⟨8, by decide⟩ image live rfl (t := p9) rfl ?_ (.nil _)
    change (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 3) 12 false) p8 = _
    rw [compareImm]
    simp [p1, p2, p3, p4, p5, p6, p7, p8, p9, regAt, w, State.advancePC, State.setPState, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have prepare :
      Traced base [event base 11 (some (.read (w s 2))), event base 12, event base 13] p11 p14 := by
    refine nextTraceAt ⟨11, by decide⟩ image live rfl (t := p12) (by
      simp [observe, p1, p2, p3, p4, p5, p6, p7, p8, p9, p11, regAt, w, State.setPState,
        State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0)) p11 = _
      have allowed : p11.mem.canRead (w p11 2 + 0) 8 = true := by
        simpa [p1, p2, p3, p4, p5, p6, p7, p8, p9, p11, regAt, w, State.setPState, State.setPC,
          State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using readPN
      rw [loadWord base p11 2 2 0 allowed]
      simp [p1, p2, p3, p4, p5, p6, p7, p8, p9, p11, p12, pn, entryPN, regAt, w, State.setPState,
        State.advancePC, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨12, by decide⟩ image live rfl (t := p13) rfl ?_ ?_
    · change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 4) (.gpr 0) 80 false) p12 = _
      simp [Program.evalInst, execInstWithSvc, evalAddSub, noCarryAdd, p1, p2, p3, p4, p5, p6, p7,
        p8, p9, p11, p12, p13, regAt, w, State.readReg, State.writeReg, State.setPState, State.advancePC,
        State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨13, by decide⟩ image live rfl (t := p14) rfl ?_ (.nil _)
    change (program base).evalInst (.logicalShift .W64 .ORR (.gpr 5) .xzr (.gpr 3) .LSL 0) p13 = _
    simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      p11, p12, p13, p14, regAt, State.readReg, State.writeReg, State.advancePC, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have reject (q : State) (img : HasImage base q.mem) (run : q.status = .Running) (atPC : q.pc = base + 120) :
      Traced base [event base 30, event base 31] q ((regAt q 0 2 (base + 124)).setPC (w q 30)) := by
    refine nextTraceAt ⟨30, by decide⟩ img run atPC (t := regAt q 0 2 (base + 124)) rfl ?_ ?_
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 2 0) q = _
      simp [Program.evalInst, execInstWithSvc, regAt, State.advancePC, State.setPC, State.writeReg,
        State.writeReg64, BitVec.add_assoc, atPC]
    refine nextTraceAt ⟨31, by decide⟩ img run rfl rfl ?_ (.nil _)
    change (regAt q 0 2 (base + 124)).setPC (w (regAt q 0 2 (base + 124)) 30) = _
    simp [regAt, w, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have discard (q : State) (img : HasImage base q.mem) (run : q.status = .Running) (atPC : q.pc = base + 112) :
      Traced base [event base 28, event base 29] q ((regAt q 0 0 (base + 116)).setPC (w q 30)) := by
    refine nextTraceAt ⟨28, by decide⟩ img run atPC (t := regAt q 0 0 (base + 116)) rfl ?_ ?_
    · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) q = _
      simp [Program.evalInst, execInstWithSvc, regAt, State.advancePC, State.setPC, State.writeReg,
        State.writeReg64, BitVec.add_assoc, atPC]
    refine nextTraceAt ⟨29, by decide⟩ img run rfl rfl ?_ (.nil _)
    change (regAt q 0 0 (base + 116)).setPC (w (regAt q 0 0 (base + 116)) 30) = _
    simp [regAt, w, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have smallCount (less : n.toNat < 12) :
      Traced base [event base 9] p9 p11 := by
    refine nextTraceAt ⟨9, by decide⟩ image live rfl (t := p11) rfl ?_ (.nil _)
    change (program base).evalInst (.bCond .CC 8) p9 = _
    rw [branchCC base p9 n 8 rfl, if_pos less]
    simp [p1, p2, p3, p4, p5, p6, p7, p8, p9, p11, regAt, last, adjustedCount, n, less, State.setPC,
      State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    funext r
    by_cases h : r = 3#5 <;> simp [h]
  have fullCount (full : ¬ n.toNat < 12) :
      Traced base [event base 9, event base 10] p9 p11 := by
    refine nextTraceAt ⟨9, by decide⟩ image live rfl (t := p10) rfl ?_ ?_
    · change (program base).evalInst (.bCond .CC 8) p9 = _
      rw [branchCC base p9 n 8 rfl, if_neg full]
      simp [p9, p10, State.advancePC, State.setPC, BitVec.add_assoc]
    refine nextTraceAt ⟨10, by decide⟩ image live rfl (t := p11) rfl ?_ (.nil _)
    change (program base).evalInst (.addSubImm .W64 .SUB (.gpr 3) (.gpr 3) 1 false) p10 = _
    have subOne (a : Word) : (AddWithCarry64 a 18446744073709551614#64 true).1 = a - 1 :=
      subCarry a 1
    simp [Program.evalInst, execInstWithSvc, evalAddSub, subOne, p1, p2, p3, p4, p5, p6, p7, p8, p9,
      p10, p11, regAt, last, adjustedCount, n, full, w, State.readReg, State.writeReg, State.setPState,
      State.advancePC, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have regs3 (r : BitVec 5) (hr : 6 ≤ r.toNat) : p3.regs.read r = s.regs.read r := by
    have r1 : r ≠ 1#5 := by intro h; rw [h] at hr; simp at hr
    have r3 : r ≠ 3#5 := by intro h; rw [h] at hr; simp at hr
    simp [p1, p2, p3, regAt, State.setPC, State.setPState, State.writeReg64, RegFile.read, RegFile.write, r1, r3]
  have regs14 (r : BitVec 5) (hr : 6 ≤ r.toNat) : p14.regs.read r = s.regs.read r := by
    have r2 : r ≠ 2#5 := by intro h; rw [h] at hr; simp at hr
    have r3 : r ≠ 3#5 := by intro h; rw [h] at hr; simp at hr
    have r4 : r ≠ 4#5 := by intro h; rw [h] at hr; simp at hr
    have r5 : r ≠ 5#5 := by intro h; rw [h] at hr; simp at hr
    simp [p4, p5, p6, p7, p8, p9, p11, p12, p13, p14, regAt, State.setPC, State.setPState, State.writeReg64,
      RegFile.read, RegFile.write, r2, r3, r4, r5]
    exact regs3 r hr
  have terminal (q : State) (qmem : q.mem = s.mem) (qsp : q.sp = s.sp)
      (qlive : q.status = .Running) (qregs : ∀ r : BitVec 5, 6 ≤ r.toNat → q.regs.read r = s.regs.read r)
      (st : Word) (returnSite : Word) (trace : Traced base (entryTrace base s) s
        ((regAt q 0 st returnSite).setPC (w q 30)))
      (inactive : ¬ entryActive s) (correct : st = if entryValid s then 0 else 2) :
      ∃ t, Traced base (entryTrace base s) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
        (∀ r : BitVec 5, 6 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧
        (entryActive s → t.pc = base + 56 ∧ w t 0 = w s 0 ∧ w t 1 = entryIndex s ∧
          w t 2 = entryPN s ∧ w t 3 = adjustedCount s ∧ w t 4 = w s 0 + 80 ∧ w t 5 = adjustedCount s) ∧
        (¬ entryActive s → t.pc = w s 30 ∧ w t 0 = if entryValid s then 0 else 2) := by
    refine ⟨_, trace, qmem, qsp, qlive, ?_, fun h => False.elim (inactive h), ?_⟩
    · intro r hr
      have r0 : r ≠ 0#5 := by intro h; rw [h] at hr; simp at hr
      simpa [regAt, State.setPC, State.writeReg64, RegFile.read, RegFile.write, r0] using qregs r hr
    · intro _
      refine ⟨?_, ?_⟩
      · simpa [w, State.readReg64] using qregs 30 (by decide)
      · simpa [regAt, w, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using correct
  by_cases tooMany : 12 < n.toNat
  · let q := p3.setPC (base + 120)
    have tail : Traced base (event base 3 :: [event base 30, event base 31]) p3
        ((regAt q 0 2 (base + 124)).setPC (w q 30)) := by
      refine nextTraceAt ⟨3, by decide⟩ image live rfl (t := q) rfl ?_ (reject q image live rfl)
      change (program base).evalInst (.bCond .HI 108) p3 = _
      rw [branchHI base p3 n 12 108 rfl]
      simp [tooMany, q, p3, State.setPC, BitVec.add_assoc]
    have invalid : ¬ entryValid s := fun h => (Nat.not_lt_of_ge h.1) tooMany
    refine terminal q rfl rfl live regs3 2 (base + 124) ?_
      (fun h => invalid h.1) (if_neg invalid).symm
    change 12 < (entryCount s).toNat at tooMany
    simpa [entryTrace, tooMany] using appendTrace preload tail
  · by_cases tooFar : n.toNat < i.toNat
    · let q := p5.setPC (base + 120)
      have tail : Traced base (event base 5 :: [event base 30, event base 31]) p5
          ((regAt q 0 2 (base + 124)).setPC (w q 30)) := by
        refine nextTraceAt ⟨5, by decide⟩ image live rfl (t := q) rfl ?_ (reject q image live rfl)
        change (program base).evalInst (.bCond .HI 100) p5 = _
        rw [branchHI base p5 i n 100 rfl, if_pos tooFar]
        simp [q, p5, State.setPC, BitVec.add_assoc]
      have invalid : ¬ entryValid s := fun h => (Nat.not_lt_of_ge h.2) tooFar
      refine terminal q rfl rfl live regs3 2 (base + 124) ?_
        (fun h => invalid h.1) (if_neg invalid).symm
      change ¬ 12 < (entryCount s).toNat at tooMany
      change (entryCount s).toNat < (entryIndex s).toNat at tooFar
      simpa [entryTrace, tooMany, tooFar] using appendTrace preload (appendTrace (countOK tooMany) tail)
    · have valid : entryValid s := ⟨Nat.le_of_not_gt tooMany, Nat.le_of_not_gt tooFar⟩
      by_cases atCapacity : i.toNat = 12
      · let q := p7.setPC (base + 112)
        have tail : Traced base (event base 7 :: [event base 28, event base 29]) p7
            ((regAt q 0 0 (base + 116)).setPC (w q 30)) := by
          refine nextTraceAt ⟨7, by decide⟩ image live rfl (t := q) rfl ?_ (discard q image live rfl)
          change (program base).evalInst (.bCond .EQ 84) p7 = _
          rw [branchEQ base p7 i 84 rfl, if_pos atCapacity]
          simp [q, p7, State.setPC, BitVec.add_assoc]
        have inactive : ¬ entryActive s := fun h => (Nat.ne_of_lt h.2) atCapacity
        refine terminal q rfl rfl live regs3 0 (base + 116) ?_ inactive (if_pos valid).symm
        change ¬ 12 < (entryCount s).toNat at tooMany
        change ¬ (entryCount s).toNat < (entryIndex s).toNat at tooFar
        change (entryIndex s).toNat = 12 at atCapacity
        have notSmall : ¬ (entryCount s).toNat < 12 := by omega
        simpa [entryTrace, tooMany, tooFar, atCapacity, notSmall] using
          appendTrace preload (appendTrace (countOK tooMany) (appendTrace (indexOK tooFar) tail))
      · have activeInput : entryActive s := ⟨valid, by
          have bound := valid.1
          have le := valid.2
          change n.toNat ≤ 12 at bound
          change i.toNat ≤ n.toNat at le
          change i.toNat < 12
          omega⟩
        refine ⟨p14, ?_, rfl, rfl, live, regs14, ?_, fun h => False.elim (h activeInput)⟩
        · change ¬ 12 < (entryCount s).toNat at tooMany
          change ¬ (entryCount s).toNat < (entryIndex s).toNat at tooFar
          change (entryIndex s).toNat ≠ 12 at atCapacity
          by_cases small : (entryCount s).toNat < 12
          · simpa [entryTrace, tooMany, tooFar, atCapacity, small] using
              appendTrace preload (appendTrace (countOK tooMany) (appendTrace (indexOK tooFar)
                (appendTrace (active atCapacity) (appendTrace (smallCount small) prepare))))
          · simpa [entryTrace, tooMany, tooFar, atCapacity, small] using
              appendTrace preload (appendTrace (countOK tooMany) (appendTrace (indexOK tooFar)
                (appendTrace (active atCapacity) (appendTrace (fullCount small) prepare))))
        · intro _
          simp [p1, p2, p3, p4, p5, p6, p7, p8, p9, p11, p12, p13, p14, i, pn, last, regAt, w,
            State.setPC, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

end Quic.RangeInsert.ARM64
