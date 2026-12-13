import Proofs.QuicCrxCompactARM64ValidateHead
import Proofs.QuicCrxCompactARM64Ranges

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def firstScanTrace (base p : Word) : List Observation :=
  [plain base 6, ⟨⟨.fetch, site base 7, 4⟩, [⟨.read, p, 16⟩], []⟩]

def scannedFirst (base : Word) (s : State) : State :=
  let p := firstRangeAddress s
  let lo := s.cpu.mem.read64 p
  let hi := s.cpu.mem.read64 (offset p 8)
  let a := s.cpu.writeReg64 (g 6) p
  let b := (a.writeReg64 (g 7) lo).writeReg64 (g 5) hi
  {s with cpu := b.setPC (site base 8)}

theorem firstScan {base stop : Word} {s : State} (pc : s.cpu.pc = site base 6)
    (live : s.cpu.status = .Running) (img : Image base s.cpu.mem)
    (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (rd0 : s.cpu.mem.canRead (firstRangeAddress s) 8 = true)
    (rd8 : s.cpu.mem.canRead (offset (firstRangeAddress s) 8) 8 = true) :
    Chain (step base stop) s (firstScanTrace base (firstRangeAddress s)) (scannedFirst base s) := by
  let p := firstRangeAddress s
  let a := (s.cpu.writeReg64 (g 6) p).setPC (site base 7)
  have adr : (program base).evalInst instructions[6] s.cpu = a := by
    change (program base).evalInst (.addSubImm .W64 .ADD (g 6) (g 0) 424 false) s.cpu = a
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, addNoCarry,
      a, p, firstRangeAddress, rangesOffset, State.readReg, State.writeReg, State.writeReg64,
      State.advancePC, State.setPC, pc, site, offset, BitVec.add_assoc]
  have load : (program base).evalInst instructions[7] a = (scannedFirst base s).cpu := by
    change (program base).evalInst (.ldp .W64 false (g 7) (g 5) (.Offset (g 6) 0)) a = _
    have rdLast : s.cpu.mem.canRead (firstRangeAddress s + 8#64) 8 = true := rd8
    simp [Program.evalInst, execInstWithSvc, execLdp, evalAddrMode, AddrMode.baseReg,
      checkAddrSPAligned, checkRegSPAligned, Memory.readSized, a, p, scannedFirst, rd0, rdLast,
      State.readReg64, State.writeReg, State.writeReg64, State.setPC, State.advancePC,
      RegFile.read, RegFile.write, site, offset, BitVec.add_assoc]
  have h6 := atStep (s := s) (t := {s with cpu := a}) (i := ⟨6, by decide⟩)
    img live pc (away _) adr rfl (o := plain base 6) (by simp [plain, observe, instructions, pc])
  have h7 := atStep (s := {s with cpu := a}) (t := scannedFirst base s) (i := ⟨7, by decide⟩)
    img live rfl (away _) load rfl
    (o := ⟨⟨.fetch, site base 7, 4⟩, [⟨.read, p, 16⟩], []⟩)
    (by simp [observe, instructions, evalAddrMode, a, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write])
  exact chainAppend h6 h7

theorem subCs (a b : Word) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

def prefixCheck (s : CPU) : Nat × Nat :=
  let lo := reg s 7#5
  let hi := reg s 5#5
  let taken := reg s 4#5
  if hi.toNat ≤ lo.toNat then (10, 68)
  else if taken = 0#64 then (11, 14)
  else if lo ≠ 0#64 then (12, 68)
  else if hi.toNat < taken.toNat then (14, 68)
  else (14, 14)

def firstCheckTrace (base : Word) (s : CPU) : List Observation :=
  (List.range ((prefixCheck s).1 - 8)).map (fun i => plain base (8+i))

theorem checkFirstRange {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 8) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop) :
    ∃ t, Chain (step base stop) s (firstCheckTrace base s.cpu) t ∧
      t.cpu.pc = site base (prefixCheck s.cpu).2 ∧
      {t.cpu with pc := s.cpu.pc, pstate := s.cpu.pstate} = s.cpu ∧ t.outside = s.outside := by
  let lo := reg s.cpu 7#5
  let hi := reg s.cpu 5#5
  let taken := reg s.cpu 4#5
  let flags := (AddWithCarry64 lo (~~~hi) true).2
  let a := (s.cpu.setPState flags).setPC (site base 9)
  have compare : (program base).evalInst instructions[8] s.cpu = a := by
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (g 7) (g 5) .LSL 0) s.cpu = a
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      a, flags, lo, hi, State.readReg, State.writeReg, State.writeReg64, State.setPC,
      State.setPState, State.advancePC, pc, site, offset, BitVec.add_assoc]
  have h8 := atStep (s := s) (t := {s with cpu := a}) (i := ⟨8, by decide⟩)
    img live pc (away _) compare rfl (o := plain base 8) (by simp [plain, observe, instructions, pc])
  let b := a.setPC (if hi.toNat ≤ lo.toNat then site base 68 else site base 10)
  have branch : (program base).evalInst instructions[9] a = b := by
    change (program base).evalInst (.bCond .CS 236) a = _
    have v : ConditionHolds .CS a.pstate = decide (hi.toNat ≤ lo.toNat) := subCs lo hi
    simp only [Program.evalInst, execInstWithSvc, v]
    by_cases empty : hi.toNat ≤ lo.toNat <;>
      simp [a, b, empty, State.setPC, State.setPState, State.advancePC, site, offset, BitVec.add_assoc]
  have h9 := atStep (s := {s with cpu := a}) (t := {s with cpu := b}) (i := ⟨9, by decide⟩)
    img live rfl (away _) branch rfl (o := plain base 9) rfl
  have run := chainAppend h8 h9
  by_cases empty : hi.toNat ≤ lo.toNat
  · refine ⟨{s with cpu := b}, ?_, ?_, ?_, rfl⟩
    · simpa [firstCheckTrace, prefixCheck, hi, lo, empty, List.range_succ] using run
    · simp [prefixCheck, hi, lo, empty, b, State.setPC]
    · simp [b, a, State.setPC, State.setPState]
  · have pc10 : b.pc = site base 10 := by simp [b, empty, State.setPC]
    let c := b.setPC (if taken = 0#64 then site base 14 else site base 11)
    have cb : (program base).evalInst instructions[10] b = c := by
      change (program base).evalInst (.cbz .W64 false (g 4) 16) b = _
      change (if taken == 0#64 then b.setPC (b.pc + 16#64) else b.advancePC) = _
      by_cases z : taken = 0#64 <;>
        simp [c, z, pc10, State.setPC, State.advancePC, site, offset, BitVec.add_assoc]
    have h10 := atStep (s := {s with cpu := b}) (t := {s with cpu := c}) (i := ⟨10, by decide⟩)
      img live pc10 (away _) cb rfl (o := plain base 10) (by simp [plain, observe, instructions, pc10])
    have run := chainAppend run h10
    by_cases z : taken = 0#64
    · refine ⟨{s with cpu := c}, ?_, ?_, ?_, rfl⟩
      · simpa [firstCheckTrace, prefixCheck, hi, lo, taken, empty, z, List.range_succ] using run
      · simp [prefixCheck, hi, lo, taken, empty, z, c, State.setPC]
      · simp [c, b, a, State.setPC, State.setPState]
    · have pc11 : c.pc = site base 11 := by simp [c, z, State.setPC]
      let d := c.setPC (if lo ≠ 0#64 then site base 68 else site base 12)
      have cbStart : (program base).evalInst instructions[11] c = d := by
        change (program base).evalInst (.cbz .W64 true (g 7) 228) c = _
        change (if (lo == 0#64) != true then c.setPC (c.pc + 228#64) else c.advancePC) = _
        by_cases firstZero : lo = 0#64 <;>
          simp [d, firstZero, pc11, State.setPC, State.advancePC, site, offset, BitVec.add_assoc]
      have h11 := atStep (s := {s with cpu := c}) (t := {s with cpu := d}) (i := ⟨11, by decide⟩)
        img live pc11 (away _) cbStart rfl (o := plain base 11) (by simp [plain, observe, instructions, pc11])
      have run := chainAppend run h11
      by_cases gap : lo ≠ 0#64
      · refine ⟨{s with cpu := d}, ?_, ?_, ?_, rfl⟩
        · simpa [firstCheckTrace, prefixCheck, hi, lo, taken, empty, z, gap, List.range_succ] using run
        · simp [prefixCheck, hi, lo, taken, empty, z, gap, d, State.setPC]
        · simp [d, c, b, a, State.setPC, State.setPState]
      · have pc12 : d.pc = site base 12 := by simp [d, gap, State.setPC]
        let flags2 := (AddWithCarry64 taken (~~~hi) true).2
        let e := (s.cpu.setPState flags2).setPC (site base 13)
        have cmpTaken : (program base).evalInst instructions[12] d = e := by
          change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (g 4) (g 5) .LSL 0) d = e
          have h4 : d.readReg .W64 (g 4) = taken := by
            simp [d, c, b, a, taken, State.readReg, State.readReg64, State.setPC, State.setPState]
          have h5 : d.readReg .W64 (g 5) = hi := by
            simp [d, c, b, a, hi, State.readReg, State.readReg64, State.setPC, State.setPState]
          simp only [Program.evalInst, execInstWithSvc, execAddSubShift]
          rw [h4, h5]
          have fifteen : (d.setPState flags2).advancePC = e := by
            simp [e, d, c, b, a, gap, z, empty, State.advancePC, State.setPC,
              State.setPState, site, offset, BitVec.add_assoc]
          simpa [flags2, evalAddSub, State.writeReg, State.writeReg64, shiftVal, shift64]
            using fifteen
        have h12 := atStep (s := {s with cpu := d}) (t := {s with cpu := e}) (i := ⟨12, by decide⟩)
          img live pc12 (away _) cmpTaken rfl (o := plain base 12)
          (by simp [plain, observe, instructions, pc12])
        let f := e.setPC (if hi.toNat < taken.toNat then site base 68 else site base 14)
        have branchTaken : (program base).evalInst instructions[13] e = f := by
          change (program base).evalInst (.bCond .HI 220) e = f
          have v : ConditionHolds .HI e.pstate = decide (hi.toNat < taken.toNat) := subHi taken hi
          simp only [Program.evalInst, execInstWithSvc, v]
          by_cases over : hi.toNat < taken.toNat <;>
            simp [e, f, over, State.setPC, State.setPState, State.advancePC, site, offset, BitVec.add_assoc]
        have h13 := atStep (s := {s with cpu := e}) (t := {s with cpu := f}) (i := ⟨13, by decide⟩)
          img live rfl (away _) branchTaken rfl (o := plain base 13) rfl
        refine ⟨{s with cpu := f}, ?_, ?_, ?_, rfl⟩
        · by_cases over : hi.toNat < taken.toNat <;>
            simpa [firstCheckTrace, prefixCheck, hi, lo, taken, empty, z, gap, over, List.range_succ]
              using chainAppend run (chainAppend h12 h13)
        · by_cases over : hi.toNat < taken.toNat <;>
            simp [prefixCheck, hi, lo, taken, empty, z, gap, over, f, State.setPC]
        · simp [f, e, State.setPC, State.setPState]

def scanTestPC (base : Word) (counter : Word) : Word :=
  if counter = 1 then site base 24 else site base 17

def countedScan (base : Word) (s : State) : State :=
  let counter := reg s.cpu 8
  let flags := (AddWithCarry64 counter (~~~1#64) true).2
  {s with cpu := (((s.cpu.writeReg64 (g 8) (counter-1)).setPState flags).setPC
    (scanTestPC base counter))}

theorem scanCounterStep {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 15) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop) :
    Chain (step base stop) s [plain base 15, plain base 16] (countedScan base s) := by
  let counter := reg s.cpu 8
  let flags := (AddWithCarry64 counter (~~~1#64) true).2
  let a := ((s.cpu.writeReg64 (g 8) (counter-1)).setPState flags).setPC (site base 16)
  have count : (program base).evalInst instructions[15] s.cpu = a := by
    change (program base).evalInst (.addSubImm .W64 .SUBS (g 8) (g 8) 1 false) s.cpu = a
    have subOne := subWord (reg s.cpu 8#5) 1#64
    change (AddWithCarry64 (reg s.cpu 8#5) 18446744073709551614#64 true).1 = _ at subOne
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      a, counter, flags, State.readReg, State.writeReg, State.writeReg64,
      State.advancePC, State.setPC, State.setPState, pc, site, offset, BitVec.add_assoc]
    rw [subOne]
  have flag : ConditionHolds .EQ flags = decide (counter = 1) := by
    change decide ((AddWithCarry64 counter (~~~1#64) true).1 = 0) = _
    rw [subWord]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    bv_omega
  have branch : (program base).evalInst instructions[16] a = (countedScan base s).cpu := by
    change (program base).evalInst (.bCond .EQ 32) a = _
    change (if ConditionHolds .EQ flags then a.setPC (a.pc + 32#64) else a.advancePC) = _
    rw [flag]
    by_cases done : reg s.cpu 8#5 = 1#64 <;>
      simp [a, countedScan, scanTestPC, done, counter, flags,
        State.setPState, State.setPC, State.advancePC, site, offset, BitVec.add_assoc]
  have h₀ := atStep (s := s) (t := {s with cpu := a}) (i := ⟨15, by decide⟩)
    img live pc (away _) count rfl (o := plain base 15) (by simp [plain, observe, instructions, pc])
  have h₁ := atStep (s := {s with cpu := a}) (t := countedScan base s) (i := ⟨16, by decide⟩)
    img live rfl (away _) branch rfl (o := plain base 16) rfl
  exact chainAppend h₀ h₁

def loadedScanRange (base : Word) (s : State) : State :=
  let p := nextRangeAddress s
  let a := s.cpu.writeReg64 (g 6) p
  let b := a.writeReg64 (g 7) (s.cpu.mem.read64 p)
  let c := b.writeReg64 (g 9) (s.cpu.mem.read64 (offset p 8))
  {s with cpu := c.setPC (site base 18)}

theorem readScanRange {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 17) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (readFirst : s.cpu.mem.canRead (nextRangeAddress s) 8 = true)
    (readSecond : s.cpu.mem.canRead (offset (nextRangeAddress s) 8) 8 = true) :
    Chain (step base stop) s
      [⟨⟨.fetch, site base 17, 4⟩, [⟨.read, nextRangeAddress s, 16⟩], []⟩]
      (loadedScanRange base s) := by
  have load : (program base).evalInst instructions[17] s.cpu = (loadedScanRange base s).cpu := by
    change (program base).evalInst (.ldp .W64 false (g 7) (g 9) (.PreIndex (g 6) 16)) s.cpu = _
    have rd16 : s.cpu.mem.canRead (s.cpu.regs.read 6#5 + 16#64) 8 = true := readFirst
    have rd24 : s.cpu.mem.canRead (s.cpu.regs.read 6#5 + 24#64) 8 = true := by
      simpa [nextRangeAddress, offset, BitVec.add_assoc, State.readReg64] using readSecond
    simp [Program.evalInst, execInstWithSvc, execLdp, evalAddrMode, AddrMode.baseReg,
      checkAddrSPAligned, checkRegSPAligned, loadedScanRange, nextRangeAddress, Memory.readSized,
      rd16, rd24, State.readReg64, State.writeReg, State.writeReg64, State.setPC, State.advancePC,
      pc, site, offset, BitVec.add_assoc]
  apply atStep img live pc (away ⟨17, by decide⟩) load rfl
  simp [observe, instructions, evalAddrMode, nextRangeAddress, offset, pc]

theorem startScan {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 14) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop) :
    Chain (step base stop) s [plain base 14]
      {s with cpu := (s.cpu.writeReg64 (g 8) (reg s.cpu 2#5)).setPC (site base 15)} := by
  have eval : (program base).evalInst instructions[14] s.cpu =
      (s.cpu.writeReg64 (g 8) (reg s.cpu 2#5)).setPC (site base 15) := by
    change (program base).evalInst (.logicalShift .W64 .ORR (g 8) .xzr (g 2) .LSL 0) s.cpu = _
    simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, pc, site, offset, BitVec.add_assoc]
  exact atStep img live pc (away ⟨14, by decide⟩) eval rfl
    (by simp [plain, observe, instructions, pc])

def nextCheckTrace (base : Word) (s : CPU) : List Observation :=
  let before := reg s 5#5
  let lo := reg s 7#5
  let hi := reg s 9#5
  if lo.toNat ≤ before.toNat then [plain base 18, plain base 19]
  else if hi.toNat ≤ lo.toNat then [plain base 18, plain base 19, plain base 20, plain base 21]
  else [plain base 18, plain base 19, plain base 20, plain base 21, plain base 22, plain base 23]

def checkedNext (base : Word) (s : State) : State :=
  let before := reg s.cpu 5#5
  let lo := reg s.cpu 7#5
  let hi := reg s.cpu 9#5
  let f1 := (AddWithCarry64 before (~~~lo) true).2
  let f2 := (AddWithCarry64 lo (~~~hi) true).2
  let pc := if lo.toNat ≤ before.toNat ∨ hi.toNat ≤ lo.toNat then 68 else 15
  let a := s.cpu.setPState (if lo.toNat ≤ before.toNat then f1 else f2)
  let b := if pc = 15 then a.writeReg64 (g 5) hi else a
  {s with cpu := b.setPC (site base pc)}

theorem checkNextRange {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 18) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop) :
    Chain (step base stop) s (nextCheckTrace base s.cpu) (checkedNext base s) := by
  let before := reg s.cpu 5#5
  let lo := reg s.cpu 7#5
  let hi := reg s.cpu 9#5
  let f1 := (AddWithCarry64 before (~~~lo) true).2
  let f2 := (AddWithCarry64 lo (~~~hi) true).2
  let a := (s.cpu.setPState f1).setPC (site base 19)
  have cmp1 : (program base).evalInst instructions[18] s.cpu = a := by
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (g 5) (g 7) .LSL 0) s.cpu = _
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      a, f1, before, lo, State.readReg, State.writeReg, State.writeReg64, State.setPC,
      State.setPState, State.advancePC, pc, site, offset, BitVec.add_assoc]
  have h18 := atStep (s := s) (t := {s with cpu := a}) (i := ⟨18, by decide⟩)
    img live pc (away _) cmp1 rfl (o := plain base 18) (by simp [observe, plain, instructions, pc])
  have test1 : ConditionHolds .CS f1 = decide (lo.toNat ≤ before.toNat) := subCs before lo
  by_cases touch : lo.toNat ≤ before.toNat
  · have branch : (program base).evalInst instructions[19] a = (checkedNext base s).cpu := by
      change (program base).evalInst (.bCond .CS 196) a = _
      change (if ConditionHolds .CS f1 then a.setPC (a.pc + 196#64) else a.advancePC) = _
      rw [test1]
      simp [a, f1, before, lo, hi, checkedNext, touch, State.setPC, State.setPState, site, offset,
        BitVec.add_assoc]
    have h19 := atStep (s := {s with cpu := a}) (t := checkedNext base s) (i := ⟨19, by decide⟩)
      img live rfl (away _) branch (by simp [checkedNext]) (o := plain base 19) rfl
    simpa [nextCheckTrace, before, lo, touch] using chainAppend h18 h19
  · let b := a.setPC (site base 20)
    have branch : (program base).evalInst instructions[19] a = b := by
      change (program base).evalInst (.bCond .CS 196) a = _
      change (if ConditionHolds .CS f1 then a.setPC (a.pc + 196#64) else a.advancePC) = _
      rw [test1]
      simp [a, b, touch, State.setPC, State.advancePC, State.setPState, site, offset, BitVec.add_assoc]
    have h19 := atStep (s := {s with cpu := a}) (t := {s with cpu := b}) (i := ⟨19, by decide⟩)
      img live rfl (away _) branch rfl (o := plain base 19) rfl
    let c := (s.cpu.setPState f2).setPC (site base 21)
    have cmp2 : (program base).evalInst instructions[20] b = c := by
      change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (g 7) (g 9) .LSL 0) b = _
      simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
        a, b, c, f2, lo, hi, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
        State.setPC, State.setPState, State.advancePC, site, offset, BitVec.add_assoc]
    have h20 := atStep (s := {s with cpu := b}) (t := {s with cpu := c}) (i := ⟨20, by decide⟩)
      img live rfl (away _) cmp2 rfl (o := plain base 20) rfl
    have run := chainAppend h18 (chainAppend h19 h20)
    have test2 : ConditionHolds .CS f2 = decide (hi.toNat ≤ lo.toNat) := subCs lo hi
    by_cases empty : hi.toNat ≤ lo.toNat
    · have jump : (program base).evalInst instructions[21] c = (checkedNext base s).cpu := by
        change (program base).evalInst (.bCond .CS 188) c = _
        change (if ConditionHolds .CS f2 then c.setPC (c.pc + 188#64) else c.advancePC) = _
        rw [test2]
        simp [c, f2, before, lo, hi, checkedNext, touch, empty, State.setPC, State.setPState,
          site, offset, BitVec.add_assoc]
      have h21 := atStep (s := {s with cpu := c}) (t := checkedNext base s) (i := ⟨21, by decide⟩)
        img live rfl (away _) jump (by simp [checkedNext]) (o := plain base 21) rfl
      simpa [nextCheckTrace, before, lo, hi, touch, empty] using chainAppend run h21
    · let d := c.setPC (site base 22)
      have jump : (program base).evalInst instructions[21] c = d := by
        change (program base).evalInst (.bCond .CS 188) c = _
        change (if ConditionHolds .CS f2 then c.setPC (c.pc + 188#64) else c.advancePC) = _
        rw [test2]
        simp [c, d, empty, State.setPC, State.advancePC, State.setPState, site, offset, BitVec.add_assoc]
      have h21 := atStep (s := {s with cpu := c}) (t := {s with cpu := d}) (i := ⟨21, by decide⟩)
        img live rfl (away _) jump rfl (o := plain base 21) rfl
      let e := (d.writeReg64 (g 5) hi).setPC (site base 23)
      have mov : (program base).evalInst instructions[22] d = e := by
        change (program base).evalInst (.logicalShift .W64 .ORR (g 5) .xzr (g 9) .LSL 0) d = _
        simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
          c, d, e, hi, State.readReg, State.writeReg, State.writeReg64, State.advancePC,
          State.setPC, State.setPState, State.readReg64, RegFile.read, RegFile.write, site, offset,
          BitVec.add_assoc]
      have h22 := atStep (s := {s with cpu := d}) (t := {s with cpu := e}) (i := ⟨22, by decide⟩)
        img live rfl (away _) mov rfl (o := plain base 22) rfl
      have back : (program base).evalInst instructions[23] e = (checkedNext base s).cpu := by
        change (program base).evalInst (.b (-32)) e = _
        simp [Program.evalInst, execInstWithSvc, checkedNext, c, d, e, f2, before, lo, hi, touch, empty,
          State.setPC, State.setPState, State.writeReg64, site, offset, BitVec.add_assoc]
      have h23 := atStep (s := {s with cpu := e}) (t := checkedNext base s) (i := ⟨23, by decide⟩)
        img live rfl (away _) back (by simp [checkedNext]) (o := plain base 23) rfl
      simpa [nextCheckTrace, before, lo, hi, touch, empty] using
        chainAppend run (chainAppend h21 (chainAppend h22 h23))

end Quic.CrxCompact.ARM64
