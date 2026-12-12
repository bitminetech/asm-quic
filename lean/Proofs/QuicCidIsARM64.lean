import Expected.QuicCidIsARM64

namespace Quic.CidIs.ARM64
open Arm64
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem advance (base : Word) (i : Nat) :
    site base i + 4#64 = site base (i + 1) := by
  unfold site
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem stepAt {base jump s t u} (i : Fin 13) {op : Instr}
    (image : HasImage base jump s.mem) (live : s.status = .Running)
    (pc : s.pc = site base i.val)
    (decoded : decode ((words jump)[i.val]'(by simpa [words] using i.isLt)) = some op)
    (exec : (program base jump).evalInst op s = t)
    {e es} (obs : Equal.ARM64.observation op s = e)
    (tail : Executes base jump es t u) : Executes base jump (e :: es) s u := by
  rw [← obs]
  obtain ⟨aligned, executable, word⟩ := image i
  apply Executes.next live
  · unfold Program.fetchMem
    rw [pc]
    change (if false then none else if _ then none else if !_ then none else _) = _
    simp [aligned, executable, word, decoded]
  · rwa [exec]

private theorem compareZero (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
  have left := a.isLt
  have right := b.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [AddWithCarry64, beq_iff_eq, if_true]
  simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_zero, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_not,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65)]
  have upper : 2 ^ 65 = 36893488147419103232 := rfl
  have lower : 2 ^ 64 = 18446744073709551616 := rfl
  rw [upper, lower] at *
  omega

private theorem comparisonCarry (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem unsignedHi (left right : Word) :
    ConditionHolds .HI (AddWithCarry64 left (~~~right) true).2 =
      decide (right.toNat < left.toNat) := by
  change ((AddWithCarry64 left (~~~right) true).2.c &&
    !(AddWithCarry64 left (~~~right) true).2.z) = _
  rw [comparisonCarry, compareZero]
  have equiv : (left == right) = decide (left.toNat = right.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.toNat_inj]
  rw [equiv]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem preserveImage {base jump pointer m} (loaded : HasImage base jump m)
    (apart : ∀ j, j < 52 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base jump (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let pc := site base i.val
  have distinct (j : Nat) (small : j < 4) : pc + BitVec.ofNat 64 j ≠ pointer := by
    unfold pc site
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (pc + BitVec.ofNat 64 j) =
        m.cells (pc + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells pc = m.cells pc := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  have sameExec : (m.write8 pointer byte).canExec pc 4 = m.canExec pc 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have sameWord : (m.write8 pointer byte).read32 pc = m.read32 pc := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

private theorem preserveImage64 {base jump pointer m} (loaded : HasImage base jump m)
    (apart : ∀ i, i < 8 → ∀ j, j < 52 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (value : Word) : HasImage base jump (m.write64 pointer value) := by
  simp only [Memory.write64, BitVec.add_zero]
  refine preserveImage ?_ (by simpa using apart 7 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 6 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 5 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 4 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 3 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 2 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 1 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 0 (by decide)) _
  exact loaded

private def regAt (s : State) (r : Reg) (v pc : Word) := (s.writeReg64 r v).setPC pc

private theorem skipLow (i : BitVec 5) (high : 6 < i.toNat) (k : Nat) (small : k ≤ 6) :
    i ≠ BitVec.ofNat 5 k := by
  intro eq
  have eqNat := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at eqNat
  omega

theorem checkedPrefix : PrefixExpected := by
  intro base jump delta s e
  let a := regAt s .x5 (count s) (site base 1)
  let b := regAt a (.gpr 6) (extent s) (site base 2)
  let c := (b.setPState (AddWithCarry64 (count s) (~~~(extent s)) true).2).setPC (site base 3)
  have readM : s.mem.canRead (s.regs.regs 2#5) 8 = true := e.secondRead
  have write : s.mem.canWrite (s.regs.regs 3#5) 8 = true := e.outputWrite
  have prep {tail after} (t : Executes base jump tail c after) :
      Executes base jump ([(base, some (s.readReg64 .x1, 8), none),
        (site base 1, some (s.readReg64 .x2, 8), none), (site base 2, none, none)] ++ tail) s after := by
    have pc : s.pc = site base 0 := by simpa [site] using e.pc
    refine stepAt ⟨0, by decide⟩ e.image e.running pc
      (op := .ldr .W64 .X64 false .x5 (.Offset .x1 0)) (by change decode 0xf9400025 = _; decide +kernel) (t := a) ?_ ?_ ?_
    · simp [a, regAt, count, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, Memory.readSized, e.firstRead, pc, State.advancePC,
        State.setPC, State.writeReg, State.writeReg64, State.readReg, advance]
    · simp [Equal.ARM64.observation, evalAddrMode, e.pc, State.readReg]
    refine stepAt (s := a) ⟨1, by decide⟩ e.image e.running rfl
      (op := .ldr .W64 .X64 false (.gpr 6) (.Offset .x2 0)) (by change decode 0xf9400046 = _; decide +kernel) (t := b) ?_ ?_ ?_
    · simp [a, b, regAt, extent, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, Memory.readSized, readM, State.advancePC, State.setPC,
        State.writeReg, State.writeReg64, State.readReg, State.readReg64, RegFile.read, RegFile.write, advance]
    · simp [a, regAt, Equal.ARM64.observation, evalAddrMode, State.setPC, State.readReg, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write]
    refine stepAt (s := b) ⟨2, by decide⟩ e.image e.running rfl
      (op := .addSubShift .W64 .SUBS .xzr .x5 (.gpr 6) .LSL 0) (by change decode 0xeb0600bf = _; decide +kernel) (t := c) ?_ rfl t
    simp [a, b, c, regAt, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal,
      shift64, State.setPC, State.setPState, State.advancePC, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, advance]
  let d := c.setPC (site base 4)
  let fail := c.setPC (site base 10)
  let bounded := (d.setPState (AddWithCarry64 (count s) (~~~(20#64)) true).2).setPC (site base 5)
  let pass := bounded.setPC (site base 6)
  let tooLong := bounded.setPC (site base 10)
  have low : CidPut.wireLimit = 20 := rfl
  have jumpShort (equal : count s = extent s) :
      (program base jump).evalInst (.bCond .NE 28) c = d := by
    simp [c, d, Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, State.setPState,
      State.advancePC, compareZero, equal, advance]
  have jumpDifferent (different : count s ≠ extent s) :
      (program base jump).evalInst (.bCond .NE 28) c = fail := by
    simp [c, fail, Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, State.setPState,
      compareZero, different, site, BitVec.add_assoc]
  have compareBound : (program base jump).evalInst (.addSubImm .W64 .SUBS .xzr .x5 20 false) d = bounded := by
    simp [a, b, c, d, bounded, regAt, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.setPC, State.setPState, State.advancePC, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, advance]
  have boundCond : ConditionHolds .HI bounded.pstate = decide (20 < (count s).toNat) :=
    unsignedHi _ _
  have jumpPass (valid : (count s).toNat ≤ CidPut.wireLimit) :
      (program base jump).evalInst (.bCond .HI 20) bounded = pass := by
    have unopened : ¬ (20 < (count s).toNat) := by omega
    change (if ConditionHolds .HI bounded.pstate then bounded.setPC (bounded.pc + 20)
      else bounded.advancePC) = pass
    rw [boundCond, decide_eq_false unopened]
    simp [pass, State.setPC, State.advancePC, show bounded.pc = site base 5 from rfl, advance]
  have jumpInvalid (invalid : ¬ (count s).toNat ≤ CidPut.wireLimit) :
      (program base jump).evalInst (.bCond .HI 20) bounded = tooLong := by
    have opened : 20 < (count s).toNat := by omega
    change (if ConditionHolds .HI bounded.pstate then bounded.setPC (bounded.pc + 20)
      else bounded.advancePC) = tooLong
    rw [boundCond, decide_eq_true opened]
    simp [tooLong, State.setPC, show bounded.pc = site base 5 from rfl, site, BitVec.add_assoc]
  have checkBound {es t u} (same : count s = extent s)
      (effect : (program base jump).evalInst (.bCond .HI 20) bounded = t)
      (rest : Executes base jump es t u) :
      Executes base jump ((prefixTrace base s ++ boundTrace base s) ++ es) s u := by
    simp only [prefixTrace, boundTrace, if_pos same, List.cons_append, List.nil_append]
    apply prep
    refine stepAt (s := c) ⟨3, by decide⟩ e.image e.running rfl
      (op := .bCond .NE 28) (by change decode 0x540000e1 = _; decide +kernel) (jumpShort same) rfl ?_
    refine stepAt (s := d) ⟨4, by decide⟩ e.image e.running rfl
      (op := .addSubImm .W64 .SUBS .xzr .x5 20 false) (by change decode 0xf10050bf = _; decide +kernel)
      compareBound rfl ?_
    exact stepAt (s := bounded) ⟨5, by decide⟩ e.image e.running rfl
      (op := .bCond .HI 20) (by change decode 0x540000a8 = _; decide +kernel) effect rfl rest
  have finish (prior : State) (atStore : prior.pc = site base 10)
      (live : prior.status = .Running) (mem : prior.mem = s.mem)
      (out : prior.readReg64 .x3 = s.readReg64 .x3)
      (fromFrame : Equal.ARM64.Frame s prior) :
      ∃ t, Executes base jump (returnTrace base s) prior t ∧
        t.pc = s.readReg64 .lr ∧ t.status = .Running ∧ t.readReg64 .x0 = 0 ∧
        t.mem = s.mem.write64 (s.readReg64 .x3) 0 ∧ Equal.ARM64.Frame s t := by
    let stored := (prior.setMem (s.mem.write64 (s.readReg64 .x3) 0)).setPC (site base 11)
    let zeroed := regAt stored .x0 0 (site base 12)
    let t := zeroed.setPC (s.readReg64 .lr)
    have held := preserveImage64 e.image e.outputApart 0
    refine ⟨t, ?_, rfl, live, rfl, rfl, ?_⟩
    · refine stepAt (s := prior) ⟨10, by decide⟩ (mem ▸ e.image) live atStore
        (op := .str .X64 .xzr (.Offset .x3 0)) (by change decode 0xf900007f = _; decide +kernel)
        (t := stored) ?_ ?_ ?_
      · have granted : prior.mem.canWrite (prior.readReg64 .x3) 8 = true := by rw [mem, out]; exact e.outputWrite
        simp [stored, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
          checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, granted, atStore, State.advancePC,
          State.setPC, State.setMem, State.readReg, advance, mem, out, e.outputWrite, show prior.readReg64 .xzr = 0#64 by rfl]
      · simp [Equal.ARM64.observation, evalAddrMode, State.readReg, atStore, out]
      refine stepAt (s := stored) ⟨11, by decide⟩ held live rfl
        (op := .moveWide .W64 .MOVZ .x0 0 0) (by change decode 0xd2800000 = _; decide +kernel)
        (t := zeroed) ?_ rfl ?_
      · simp [zeroed, regAt, Program.evalInst, execInstWithSvc, State.writeReg, State.advancePC,
          State.setPC, show stored.pc = site base 11 from rfl, State.writeReg64, advance, stored]
      refine stepAt (s := zeroed) ⟨12, by decide⟩ held live rfl
        (op := .ret .lr) (by change decode 0xd65f03c0 = _; decide +kernel) (t := t) ?_ rfl (.stop _)
      have link : prior.readReg64 .lr = s.readReg64 .lr := fromFrame.1 30 (by decide)
      simp [zeroed, stored, t, regAt, Program.evalInst, execInstWithSvc, State.setPC,
        State.setMem, State.readReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
        show prior.regs.regs 30#5 = s.regs.regs 30#5 from link]
    · refine ⟨?_, fromFrame.2⟩
      intro i high
      simpa [t, zeroed, stored, regAt, State.setPC, State.setMem, State.writeReg64,
        RegFile.read, RegFile.write, skipLow i high 0 (by decide)] using fromFrame.1 i high
  have failFrame : Equal.ARM64.Frame s fail := by
    refine ⟨?_, rfl⟩
    intro i high
    simp [fail, c, b, a, regAt, State.setPC, State.setPState, State.writeReg64,
      RegFile.read, RegFile.write, skipLow i high 5 (by decide), skipLow i high 6 (by decide)]
  have longFrame : Equal.ARM64.Frame s tooLong := by
    simpa [tooLong, bounded, d, fail, State.setPC, State.setPState, Equal.ARM64.Frame]
      using failFrame
  by_cases lengths : count s = extent s
  · by_cases valid : (count s).toNat ≤ CidPut.wireLimit
    · rw [if_pos (show compares s from ⟨lengths, valid⟩)]
      let e₁ := regAt pass .x5 (s.readReg64 .x1) (site base 7)
      let f := regAt e₁ .x1 (payload s) (site base 8)
      let g := regAt f .x2 (s.readReg64 .x1) (site base 9)
      let t := g.setPC (tailPC base delta)
      refine ⟨t, ?_, rfl, e.running, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · apply checkBound lengths (jumpPass valid)
        refine stepAt (s := pass) ⟨6, by decide⟩ e.image e.running rfl
          (op := .logicalShift .W64 .ORR .x5 .xzr .x1 .LSL 0)
          (by change decode 0xaa0103e5 = _; decide +kernel) (t := e₁) ?_ rfl ?_
        · simp [a, b, c, d, bounded, pass, e₁, regAt, Program.evalInst, execInstWithSvc,
            shiftVal, shift64, State.setPC, State.setPState, State.advancePC, State.readReg,
            State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write, evalLogical, advance]
        refine stepAt (s := e₁) ⟨7, by decide⟩ e.image e.running rfl
          (op := .addSubImm .W64 .ADD .x1 .x2 8 false)
          (by change decode 0x91002041 = _; decide +kernel) (t := f) ?_ rfl ?_
        · simp [a, b, c, d, bounded, pass, e₁, f, regAt, Program.evalInst, execInstWithSvc,
            execAddSubImm, evalAddSub, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm, State.setPC, State.setPState, State.advancePC,
            State.readReg, State.readReg64, State.writeReg, State.writeReg64, RegFile.read,
            RegFile.write, advance, payload, Equal.address, payloadOffset]
          rw [BitVec.add_comm]
          exact advance base 7
        refine stepAt (s := f) ⟨8, by decide⟩ e.image e.running rfl
          (op := .logicalShift .W64 .ORR .x2 .xzr .x5 .LSL 0)
          (by change decode 0xaa0503e2 = _; decide +kernel) (t := g) ?_ rfl ?_
        · simp [a, b, c, d, bounded, pass, e₁, f, g, regAt, Program.evalInst, execInstWithSvc,
            shiftVal, shift64, State.setPC, State.setPState, State.advancePC, State.readReg,
            State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write, evalLogical, advance]
        exact stepAt (s := g) ⟨9, by decide⟩ e.image e.running rfl e.jumpDecode rfl rfl (.stop _)
      · refine ⟨?_, rfl⟩
        intro i high
        simp [t, g, f, e₁, pass, bounded, d, c, b, a, regAt, State.setPC, State.setPState,
          State.writeReg64, RegFile.read, RegFile.write, skipLow i high 1 (by decide),
          skipLow i high 2 (by decide), skipLow i high 5 (by decide), skipLow i high 6 (by decide)]
    · rw [if_neg (show ¬ compares s from fun h => valid h.2)]
      obtain ⟨t, rest, facts⟩ := finish tooLong rfl e.running rfl rfl longFrame
      exact ⟨t, checkBound lengths (jumpInvalid valid) rest, facts⟩
  · rw [if_neg (show ¬ compares s from fun h => lengths h.1)]
    obtain ⟨t, rest, facts⟩ := finish fail rfl e.running rfl rfl failFrame
    refine ⟨t, ?_, facts⟩
    simp only [prefixTrace, boundTrace, if_neg lengths, List.cons_append, List.nil_append]
    apply prep
    exact stepAt (s := c) ⟨3, by decide⟩ e.image e.running rfl
      (op := .bCond .NE 28) (by change decode 0x540000e1 = _; decide +kernel) (jumpDifferent lengths) rfl rest

end Quic.CidIs.ARM64
