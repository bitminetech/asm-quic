import Expected.QuicBytesIsARM64

namespace Quic.BytesIs.ARM64
open Arm64
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem advance (base : Word) (i : Nat) :
    site base i + 4#64 = site base (i + 1) := by
  unfold site
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem stepAt {base jump s t u} (i : Fin 12) {op : Instr}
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

private theorem preserveImage {base jump pointer m} (loaded : HasImage base jump m)
    (apart : ∀ j, j < 48 → pointer ≠ base + BitVec.ofNat 64 j)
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
    (apart : ∀ i, i < 8 → ∀ j, j < 48 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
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
  have readM : s.mem.canRead (s.regs.regs 3#5) 8 = true := e.secondRead
  have write : s.mem.canWrite (s.regs.regs 4#5) 8 = true := e.outputWrite
  have prep {tail after} (t : Executes base jump tail c after) :
      Executes base jump ([(base, some (s.readReg64 .x1, 8), none),
        (site base 1, some (s.readReg64 .x3, 8), none), (site base 2, none, none)] ++ tail) s after := by
    have pc : s.pc = site base 0 := by simpa [site] using e.pc
    refine stepAt ⟨0, by decide⟩ e.image e.running pc
      (op := .ldr .W64 .X64 false .x5 (.Offset .x1 0)) (by change decode 0xf9400025 = _; decide +kernel) (t := a) ?_ ?_ ?_
    · simp [a, regAt, count, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, Memory.readSized, e.firstRead, pc, State.advancePC,
        State.setPC, State.writeReg, State.writeReg64, State.readReg, advance]
    · simp [Equal.ARM64.observation, evalAddrMode, e.pc, State.readReg]
    refine stepAt (s := a) ⟨1, by decide⟩ e.image e.running rfl
      (op := .ldr .W64 .X64 false (.gpr 6) (.Offset .x3 0)) (by change decode 0xf9400066 = _; decide +kernel) (t := b) ?_ ?_ ?_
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
  by_cases lengths : count s = extent s
  · rw [if_pos lengths]
    let d := c.setPC (site base 4)
    let e₁ := regAt d .x5 (s.readReg64 .x1) (site base 5)
    let f := regAt e₁ .x1 (s.readReg64 .x2) (site base 6)
    let g := regAt f .x2 (s.readReg64 .x1) (site base 7)
    let h := regAt g .x3 (s.readReg64 .x4) (site base 8)
    let t := h.setPC (tailPC base delta)
    refine ⟨t, ?_, rfl, e.running, rfl, rfl, rfl, rfl, rfl, ?_⟩
    · apply prep
      refine stepAt (s := c) ⟨3, by decide⟩ e.image e.running rfl
        (op := .bCond .NE 24) (by change decode 0x540000c1 = _; decide +kernel) (t := d) ?_ rfl ?_
      · simp [c, d, Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, State.setPState,
          State.advancePC, compareZero, lengths, advance]
      refine stepAt (s := d) ⟨4, by decide⟩ e.image e.running rfl
        (op := .logicalShift .W64 .ORR .x5 .xzr .x1 .LSL 0) (by change decode 0xaa0103e5 = _; decide +kernel) (t := e₁) ?_ rfl ?_
      · simp [a, b, c, d, e₁, regAt, Program.evalInst, execInstWithSvc, shiftVal, shift64,
          State.setPC, State.setPState, State.advancePC, State.readReg, State.readReg64,
          State.writeReg, State.writeReg64, RegFile.read, RegFile.write, evalLogical, advance]
      refine stepAt (s := e₁) ⟨5, by decide⟩ e.image e.running rfl
        (op := .logicalShift .W64 .ORR .x1 .xzr .x2 .LSL 0) (by change decode 0xaa0203e1 = _; decide +kernel) (t := f) ?_ rfl ?_
      · simp [a, b, c, d, e₁, f, regAt, Program.evalInst, execInstWithSvc, shiftVal, shift64,
          State.setPC, State.setPState, State.advancePC, State.readReg, State.readReg64,
          State.writeReg, State.writeReg64, RegFile.read, RegFile.write, evalLogical, advance]
      refine stepAt (s := f) ⟨6, by decide⟩ e.image e.running rfl
        (op := .logicalShift .W64 .ORR .x2 .xzr .x5 .LSL 0) (by change decode 0xaa0503e2 = _; decide +kernel) (t := g) ?_ rfl ?_
      · simp [a, b, c, d, e₁, f, g, regAt, Program.evalInst, execInstWithSvc, shiftVal, shift64,
          State.setPC, State.setPState, State.advancePC, State.readReg, State.readReg64,
          State.writeReg, State.writeReg64, RegFile.read, RegFile.write, evalLogical, advance]
      refine stepAt (s := g) ⟨7, by decide⟩ e.image e.running rfl
        (op := .logicalShift .W64 .ORR .x3 .xzr .x4 .LSL 0) (by change decode 0xaa0403e3 = _; decide +kernel) (t := h) ?_ rfl ?_
      · simp [a, b, c, d, e₁, f, g, h, regAt, Program.evalInst, execInstWithSvc, shiftVal, shift64,
          State.setPC, State.setPState, State.advancePC, State.readReg, State.readReg64,
          State.writeReg, State.writeReg64, RegFile.read, RegFile.write, evalLogical, advance]
      exact stepAt (s := h) ⟨8, by decide⟩ e.image e.running rfl (show decode jump = some (.b delta) from e.jumpDecode) rfl rfl (.stop _)
    · refine ⟨?_, rfl⟩
      intro i high
      simp [t, h, g, f, e₁, d, c, b, a, regAt, State.setPC, State.setPState, State.writeReg64,
        RegFile.read, RegFile.write, skipLow i high 1 (by decide), skipLow i high 2 (by decide),
        skipLow i high 3 (by decide), skipLow i high 5 (by decide), skipLow i high 6 (by decide)]
  · rw [if_neg lengths]
    let d := c.setPC (site base 9)
    let f := (d.setMem (s.mem.write64 (s.readReg64 .x4) 0)).setPC (site base 10)
    let g := regAt f .x0 0 (site base 11)
    let t := g.setPC (s.readReg64 .lr)
    refine ⟨t, ?_, rfl, e.running, rfl, rfl, ?_⟩
    · have held := preserveImage64 e.image e.outputApart 0
      apply prep
      refine stepAt (s := c) ⟨3, by decide⟩ e.image e.running rfl
        (op := .bCond .NE 24) (by change decode 0x540000c1 = _; decide +kernel) (t := d) ?_ rfl ?_
      · simp [c, d, Program.evalInst, execInstWithSvc, ConditionHolds, State.setPC, State.setPState,
          compareZero, lengths, site, BitVec.add_assoc]
      refine stepAt (s := d) ⟨9, by decide⟩ e.image e.running rfl
        (op := .str .X64 .xzr (.Offset .x4 0)) (by change decode 0xf900009f = _; decide +kernel) (t := f) ?_ ?_ ?_
      · simp [a, b, c, d, f, regAt, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
          checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, write, State.advancePC,
          State.setPC, State.setPState, State.setMem, State.readReg, State.readReg64, State.writeReg64,
          RegFile.read, RegFile.write, advance]
      · simp [a, b, c, d, regAt, Equal.ARM64.observation, evalAddrMode, State.setPC, State.setPState,
          State.readReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
      refine stepAt (s := f) ⟨10, by decide⟩ held e.running rfl
        (op := .moveWide .W64 .MOVZ .x0 0 0) (by change decode 0xd2800000 = _; decide +kernel) (t := g) ?_ rfl ?_
      · simp [g, regAt, Program.evalInst, execInstWithSvc, State.writeReg, State.advancePC, State.setPC,
          show f.pc = site base 10 from rfl, State.writeReg64, advance, f]
      refine stepAt (s := g) ⟨11, by decide⟩ held e.running rfl
        (op := .ret .lr) (by change decode 0xd65f03c0 = _; decide +kernel) (t := t) ?_ rfl (.stop _)
      simp [a, b, c, d, f, g, t, regAt, Program.evalInst, execInstWithSvc, State.setPC,
        State.setPState, State.setMem, State.readReg, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write]
    · refine ⟨?_, rfl⟩
      intro i high
      simp [t, g, f, d, c, b, a, regAt, State.setPC, State.setPState, State.setMem, State.writeReg64,
        RegFile.read, RegFile.write, skipLow i high 0 (by decide), skipLow i high 5 (by decide),
        skipLow i high 6 (by decide)]

end Quic.BytesIs.ARM64
