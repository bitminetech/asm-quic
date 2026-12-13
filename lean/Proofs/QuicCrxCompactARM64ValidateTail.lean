import Proofs.QuicCrxCompactARM64Publish

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def tailPlan (base taken last : Word) : Nat × Nat :=
  if last.toNat < taken.toNat then (26, 68)
  else if 2^64 ≤ base.toNat + last.toNat then (28, 68)
  else if (base + last) >>> (62 : Nat) ≠ 0#64 then (30, 68)
  else if Quic.Reference.CrxCompact.capacity < last.toNat then (32, 66)
  else if taken = 0#64 then (33, 70)
  else (33, 33)

def checkedTail (s : CPU) : Nat × Nat := tailPlan (reg s 3#5) (reg s 4#5) (reg s 5#5)

theorem checkTailReference (s : CPU) :
    (checkedTail s).2 =
      if (reg s 5#5).toNat < (reg s 4#5).toNat ∨
            Quic.Reference.CrxCompact.maxCryptoOffset < (reg s 3#5).toNat + (reg s 5#5).toNat
      then 68
      else if Quic.Reference.CrxCompact.capacity < (reg s 5#5).toNat then 66
      else if reg s 4#5 = 0#64 then 70 else 33 := by
  have b := (reg s 3#5).isLt
  have e := (reg s 5#5).isLt
  unfold checkedTail tailPlan
  split <;> rename_i ht
  · simp [ht]
  · simp only [ht, false_or]
    split <;> rename_i overflow
    · have limit : Quic.Reference.CrxCompact.maxCryptoOffset < (reg s 3#5).toNat + (reg s 5#5).toNat := by
        unfold Quic.Reference.CrxCompact.maxCryptoOffset
        omega
      simp [limit]
    · have natSum : ((reg s 3#5) + (reg s 5#5)).toNat = (reg s 3#5).toNat + (reg s 5#5).toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have noWrap : (reg s 3#5).toNat ≤ ((reg s 3#5) + (reg s 5#5)).toNat := by omega
      have good := absoluteEndCheck (reg s 3#5) (reg s 5#5)
      rw [and_iff_right noWrap] at good
      split <;> rename_i shift
      · have limit : Quic.Reference.CrxCompact.maxCryptoOffset < (reg s 3#5).toNat + (reg s 5#5).toNat := by
          exact Nat.lt_of_not_ge fun bound => shift (good.mpr bound)
        simp [limit]
      · have limit : (reg s 3#5).toNat + (reg s 5#5).toNat ≤ Quic.Reference.CrxCompact.maxCryptoOffset :=
          good.mp (Classical.byContradiction shift)
        simp [Nat.not_lt.mpr limit]
        split <;> simp_all <;> split <;> simp_all

theorem subHi (a b : Word) :
    ConditionHolds .HI (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat < a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  have carry : (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
    change sum.msb = _
    rw [BitVec.msb_eq_decide, sumNat]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  have zero : (AddWithCarry64 a (~~~b) true).2.z = decide (a = b) := by
    change decide ((AddWithCarry64 a (~~~b) true).1 = 0) = _
    rw [subWord]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    bv_omega
  simp only [ConditionHolds, carry, zero]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    ← BitVec.toNat_inj]
  omega

private theorem addCarry (a b : Word) :
    ConditionHolds .CS (AddWithCarry64 a b false).2 = decide (2^64 ≤ a.toNat + b.toNat) := by
  let sum := 0#65 + (b.setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = a.toNat + b.toNat := by
    simp only [sum, BitVec.zero_add, BitVec.toNat_add, BitVec.toNat_setWidth]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]

private theorem topBits (v : Word) :
    evalBitfield .W64 .UBFM v v 62 63 = v >>> (62 : Nat) := by
  simp [evalBitfield, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide]

def tailTrace (base : Word) (s : CPU) : List Observation :=
  (List.range ((checkedTail s).1 - 24)).map (fun i => plain base (24+i))

theorem validateTail {base stop : Word} {s : State} (pc : s.cpu.pc = site base 24)
    (live : s.cpu.status = .Running) (img : Image base s.cpu.mem)
    (away : ∀ i : Fin words.length, site base i.val ≠ stop) :
    ∃ t, Chain (step base stop) s (tailTrace base s.cpu) t ∧
      t.cpu.pc = site base (checkedTail s.cpu).2 ∧ t.cpu.mem = s.cpu.mem ∧
      t.cpu.status = s.cpu.status ∧ t.outside = s.outside ∧
      {t.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate} = s.cpu ∧
      ∀ r : BitVec 5, r ≠ 7#5 → t.cpu.regs.read r = s.cpu.regs.read r := by
  let taken := reg s.cpu 4#5
  let last := reg s.cpu 5#5
  let origin := reg s.cpu 3#5
  let flags1 := (AddWithCarry64 taken (~~~last) true).2
  let a := (s.cpu.setPState flags1).setPC (site base 25)
  have cmp1 : (program base).evalInst instructions[24] s.cpu = a := by
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (g 4) (g 5) .LSL 0) s.cpu = a
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setPState,
      pc, site, offset, BitVec.add_assoc, a, flags1, taken, last]
  have h24 := atStep (s := s) (t := {s with cpu := a}) (i := ⟨24, by decide⟩)
    img live pc (away _) cmp1 rfl (o := plain base 24) (by simp [plain, observe, instructions, pc])
  by_cases badTaken : last.toNat < taken.toNat
  · let t := {s with cpu := a.setPC (site base 68)}
    have br : (program base).evalInst instructions[25] a = t.cpu := by
      change (program base).evalInst (.bCond .HI 172) a = _
      have flag : ConditionHolds .HI flags1 = true := (subHi taken last).trans (decide_eq_true badTaken)
      simp [Program.evalInst, execInstWithSvc, a, t, flag, State.setPC, State.setPState,
        site, offset, BitVec.add_assoc]
    have h25 := atStep (s := {s with cpu := a}) (t := t) (i := ⟨25, by decide⟩)
      img live rfl (away _) br rfl (o := plain base 25) rfl
    refine ⟨t, ?_, ?_, rfl, rfl, rfl, (by cases s; rfl), fun _ _ => rfl⟩
    · simpa [tailTrace, checkedTail, tailPlan, taken, last, badTaken, List.range_succ] using chainAppend h24 h25
    · simp [checkedTail, tailPlan, taken, last, badTaken, t, a, State.setPC]
  · let b := a.setPC (site base 26)
    have br : (program base).evalInst instructions[25] a = b := by
      change (program base).evalInst (.bCond .HI 172) a = _
      have flag : ConditionHolds .HI flags1 = false := (subHi taken last).trans (decide_eq_false badTaken)
      simp [Program.evalInst, execInstWithSvc, a, b, flag, State.setPC, State.setPState,
        State.advancePC, site, offset, BitVec.add_assoc]
    have h25 := atStep (s := {s with cpu := a}) (t := {s with cpu := b}) (i := ⟨25, by decide⟩)
      img live rfl (away _) br rfl (o := plain base 25) rfl
    let flags2 := (AddWithCarry64 origin last false).2
    let c := ((b.writeReg64 (g 7) (origin+last)).setPState flags2).setPC (site base 27)
    have sum : (program base).evalInst instructions[26] b = c := by
      change (program base).evalInst (.addSubShift .W64 .ADDS (g 7) (g 3) (g 5) .LSL 0) b = c
      simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
        addNoCarry, a, b, c, origin, last, flags2, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
        State.advancePC, State.setPC, State.setPState, site, offset, BitVec.add_assoc]
    have h26 := atStep (s := {s with cpu := b}) (t := {s with cpu := c}) (i := ⟨26, by decide⟩)
      img live rfl (away _) sum rfl (o := plain base 26) rfl
    have runSoFar := chainAppend h24 (chainAppend h25 h26)
    by_cases overflow : 2^64 ≤ origin.toNat + last.toNat
    · let t := {s with cpu := c.setPC (site base 68)}
      have brSum : (program base).evalInst instructions[27] c = t.cpu := by
        change (program base).evalInst (.bCond .CS 164) c = _
        have flag : ConditionHolds .CS flags2 = true := (addCarry origin last).trans (decide_eq_true overflow)
        simp [Program.evalInst, execInstWithSvc, a, b, c, t, flag, State.setPC, State.setPState,
          site, offset, BitVec.add_assoc]
      have h27 := atStep (s := {s with cpu := c}) (t := t) (i := ⟨27, by decide⟩)
        img live rfl (away _) brSum rfl (o := plain base 27) rfl
      refine ⟨t, ?_, ?_, rfl, rfl, rfl, (by cases s; rfl), ?_⟩
      · simpa [tailTrace, checkedTail, tailPlan, taken, last, origin, badTaken, overflow, List.range_succ]
          using chainAppend runSoFar h27
      · simp [checkedTail, tailPlan, taken, last, origin, badTaken, overflow, t, c, State.setPC]
      · intro r nr
        simp [t, a, b, c, State.setPC, State.setPState, State.readReg64, State.writeReg64,
          RegFile.read, RegFile.write, nr]
    · let d := c.setPC (site base 28)
      have brSum : (program base).evalInst instructions[27] c = d := by
        change (program base).evalInst (.bCond .CS 164) c = _
        have flag : ConditionHolds .CS flags2 = false := (addCarry origin last).trans (decide_eq_false overflow)
        simp [Program.evalInst, execInstWithSvc, a, b, c, d, flag, State.setPC, State.setPState,
          State.advancePC, site, offset, BitVec.add_assoc]
      have h27 := atStep (s := {s with cpu := c}) (t := {s with cpu := d}) (i := ⟨27, by decide⟩)
        img live rfl (away _) brSum rfl (o := plain base 27) rfl
      let top := (origin+last) >>> (62 : Nat)
      let e := (d.writeReg64 (g 7) top).setPC (site base 29)
      have shift : (program base).evalInst instructions[28] d = e := by
        change (program base).evalInst (.bitfield .W64 .UBFM (g 7) (g 7) 62 63) d = e
        simp [Program.evalInst, execInstWithSvc, execBitfield, topBits, a, b, c, d, e, top,
          State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
          State.setPC, State.setPState, RegFile.read, RegFile.write, site, offset, BitVec.add_assoc]
      have h28 := atStep (s := {s with cpu := d}) (t := {s with cpu := e}) (i := ⟨28, by decide⟩)
        img live rfl (away _) shift rfl (o := plain base 28) rfl
      let f := e.setPC (if top = 0 then site base 30 else site base 68)
      have brTop : (program base).evalInst instructions[29] e = f := by
        change (program base).evalInst (.cbz .W64 true (g 7) 156) e = f
        have hv : e.readReg .W64 (g 7#5) = top := by
          simp [e, State.readReg, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
        change (if (e.readReg .W64 (g 7#5) == 0#64) != true then
          e.setPC (e.pc + 156#64) else e.advancePC) = _
        rw [hv]
        by_cases z : top = 0#64 <;>
          simp [f, e, z, State.setPC, State.advancePC, site, offset, BitVec.add_assoc]
      have h29 := atStep (s := {s with cpu := e}) (t := {s with cpu := f}) (i := ⟨29, by decide⟩)
        img live rfl (away _) brTop rfl (o := plain base 29) rfl
      have runSoFar := chainAppend runSoFar (chainAppend h27 (chainAppend h28 h29))
      by_cases huge : top ≠ 0#64
      · refine ⟨{s with cpu := f}, ?_, ?_, rfl, rfl, rfl, (by cases s; rfl), ?_⟩
        · simpa [tailTrace, checkedTail, tailPlan, taken, last, origin, top, badTaken, overflow, huge,
            List.range_succ] using runSoFar
        · simp [checkedTail, tailPlan, taken, last, origin, top, badTaken, overflow, huge, f, State.setPC]
        · intro r nr
          simp [f, e, d, c, a, b, State.setPC, State.setPState, State.readReg64,
            State.writeReg64, RegFile.read, RegFile.write, nr]
      · have pc30 : f.pc = site base 30 := by simp [f, Classical.byContradiction huge, State.setPC]
        let flags3 := (AddWithCarry64 last (~~~4080#64) true).2
        let k := (f.setPState flags3).setPC (site base 31)
        have cmp3 : (program base).evalInst instructions[30] f = k := by
          change (program base).evalInst (.addSubImm .W64 .SUBS .xzr (g 5) 4080 false) f = k
          have hv : f.readReg .W64 (g 5) = last := by
            simp [f, e, d, c, b, a, last, State.readReg, State.readReg64,
              State.writeReg64, State.setPC, State.setPState, RegFile.read, RegFile.write]
          simp only [Program.evalInst, execInstWithSvc, execAddSubImm]
          rw [hv]
          simp [evalAddSub, State.writeReg, State.writeReg64, State.setPC, State.setPState,
            State.advancePC, k, flags3, pc30, site, offset, BitVec.add_assoc]
        have h30 := atStep (s := {s with cpu := f}) (t := {s with cpu := k}) (i := ⟨30, by decide⟩)
          img live pc30 (away _) cmp3 rfl (o := plain base 30) (by simp [plain, observe, instructions, pc30])
        let l := k.setPC (if 4080 < last.toNat then site base 66 else site base 32)
        have brCap : (program base).evalInst instructions[31] k = l := by
          change (program base).evalInst (.bCond .HI 140) k = l
          have flag : ConditionHolds .HI k.pstate = decide (4080 < last.toNat) :=
            subHi last 4080#64
          simp only [Program.evalInst, execInstWithSvc, flag]
          by_cases cap : 4080 < last.toNat <;>
            simp [l, k, cap, State.setPC, State.setPState, State.advancePC, site, offset, BitVec.add_assoc]
        have h31 := atStep (s := {s with cpu := k}) (t := {s with cpu := l}) (i := ⟨31, by decide⟩)
          img live rfl (away _) brCap rfl (o := plain base 31) rfl
        have runSoFar := chainAppend runSoFar (chainAppend h30 h31)
        by_cases cap : 4080 < last.toNat
        · refine ⟨{s with cpu := l}, ?_, ?_, rfl, rfl, rfl, (by cases s; rfl), ?_⟩
          · simpa [tailTrace, checkedTail, tailPlan, Quic.Reference.CrxCompact.capacity, taken, last,
              origin, top, badTaken, overflow, huge, cap, List.range_succ] using runSoFar
          · simp [checkedTail, tailPlan, Quic.Reference.CrxCompact.capacity, taken, last, origin, top,
              badTaken, overflow, huge, cap, l, State.setPC]
          · intro r nr
            simp [l, k, f, e, d, c, a, b, State.setPC, State.setPState, State.readReg64,
              State.writeReg64, RegFile.read, RegFile.write, nr]
        · have pc32 : l.pc = site base 32 := by simp [l, cap, State.setPC]
          let t := {s with cpu := l.setPC (if taken = 0#64 then site base 70 else site base 33)}
          have brTaken : (program base).evalInst instructions[32] l = t.cpu := by
            change (program base).evalInst (.cbz .W64 false (g 4) 152) l = _
            have ht : l.readReg .W64 (g 4#5) = taken := by
              simp [l, k, f, e, d, c, b, a, taken, State.readReg, State.readReg64,
                State.writeReg64, State.setPC, State.setPState, RegFile.read, RegFile.write]
            change (if l.readReg .W64 (g 4#5) == 0#64 then
              l.setPC (l.pc + 152#64) else l.advancePC) = _
            rw [ht]
            by_cases z : taken = 0#64 <;>
              simp [t, l, z, cap, k, State.setPC, State.setPState, State.advancePC,
                site, offset, BitVec.add_assoc]
          have h32 := atStep (s := {s with cpu := l}) (t := t) (i := ⟨32, by decide⟩)
            img live pc32 (away _) brTaken rfl (o := plain base 32)
            (by simp [plain, observe, instructions, pc32])
          refine ⟨t, ?_, ?_, rfl, rfl, rfl, (by cases s; rfl), ?_⟩
          · have total : (checkedTail s.cpu).1 = 33 := by
              by_cases zero : reg s.cpu 4#5 = 0#64 <;>
                simp [checkedTail, tailPlan, Quic.Reference.CrxCompact.capacity, taken, last, origin, top,
                  badTaken, overflow, huge, cap, zero]
            simpa [tailTrace, total, List.range_succ] using chainAppend runSoFar h32
          · by_cases zero : reg s.cpu 4#5 = 0#64 <;>
              simp [checkedTail, tailPlan, Quic.Reference.CrxCompact.capacity, taken, last, origin, top,
                badTaken, overflow, huge, cap, t, State.setPC, zero]
          · intro r nr
            simp [t, l, k, f, e, d, c, a, b, State.setPC, State.setPState, State.readReg64,
              State.writeReg64, RegFile.read, RegFile.write, nr]

end Quic.CrxCompact.ARM64
