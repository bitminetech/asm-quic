import Proofs.QuicCrxCompactARM64Publish

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def storeRange (m : Memory) (p x y : Word) : Memory :=
  (m.write64 p x).write64 (offset p 8) y

theorem storeRangeView (m : Memory) (p x y : Word) :
    (storeRange m p x y).read8 =
      encodeWord (encodeWord m.read8 p x) (offset p 8) y := by
  simp only [storeRange, write64ByteView]

theorem storeRangeImage {base p : Word} {m : Memory} (img : Image base m)
    (apart : ∀ i j, i < 16 → j < 288 → offset p i ≠ offset base j) (x y : Word) :
    Image base (storeRange m p x y) := by
  unfold storeRange
  apply write64Image (write64Image img ?_ _) ?_
  · intro i j hi hj
    exact apart i j (by omega) hj
  · intro i j hi hj
    rw [offsetAdd]
    exact apart (8+i) j (by omega) hj

def firstRangeAddress (s : State) : Word := offset (reg s.cpu 0) rangesOffset

def shiftFirstTrace (base p : Word) : List Observation :=
  [plain base 44, plain base 45,
    ⟨⟨.fetch, site base 46, 4⟩, [⟨.read, offset p 8, 8⟩], []⟩,
    plain base 47, ⟨⟨.fetch, site base 48, 4⟩, [⟨.write, p, 16⟩], []⟩]

def shiftedFirst (base : Word) (s : State) : State :=
  let p := firstRangeAddress s
  let y := s.cpu.mem.read64 (offset p 8) - reg s.cpu 4
  let a := s.cpu.writeReg64 (g 6) p
  let b := a.writeReg64 (g 8) (reg s.cpu 2)
  let c := b.writeReg64 (g 9) y
  {s with cpu := (c.setMem (storeRange s.cpu.mem p 0 y)).setPC (site base 49)}

theorem shiftFirstRange {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 44) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (readLast : s.cpu.mem.canRead (offset (firstRangeAddress s) 8) 8 = true)
    (writeFirst : s.cpu.mem.canWrite (firstRangeAddress s) 8 = true)
    (writeLast : s.cpu.mem.canWrite (offset (firstRangeAddress s) 8) 8 = true) :
    Chain (step base stop) s (shiftFirstTrace base (firstRangeAddress s)) (shiftedFirst base s) := by
  let p := firstRangeAddress s
  let y := s.cpu.mem.read64 (offset p 8)
  let a := (s.cpu.writeReg64 (g 6) p).setPC (site base 45)
  let b := (a.writeReg64 (g 8) (reg s.cpu 2)).setPC (site base 46)
  let c := (b.writeReg64 (g 9) y).setPC (site base 47)
  let d := (c.writeReg64 (g 9) (y - reg s.cpu 4)).setPC (site base 48)
  have adr : (program base).evalInst instructions[44] s.cpu = a := by
    change (program base).evalInst (.addSubImm .W64 .ADD (g 6) (g 0) 424 false) s.cpu = a
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, addNoCarry,
      a, p, firstRangeAddress, rangesOffset, State.readReg, State.writeReg, State.writeReg64,
      State.advancePC, State.setPC, pc, site, offset, BitVec.add_assoc]
  have count : (program base).evalInst instructions[45] a = b := by
    change (program base).evalInst (.logicalShift .W64 .ORR (g 8) .xzr (g 2) .LSL 0) a = b
    simp [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      a, b, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write, State.advancePC, State.setPC, site, offset, BitVec.add_assoc]
  have load : (program base).evalInst instructions[46] b = c := by
    change (program base).evalInst (.ldr .W64 .X64 false (g 9) (.Offset (g 6) 8)) b = c
    have rd : s.cpu.mem.canRead (s.cpu.regs.regs 0#5 + 432#64) 8 = true := by
      simpa [firstRangeAddress, rangesOffset, offset, BitVec.add_assoc,
        State.readReg64, RegFile.read] using readLast
    simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, AddrMode.baseReg,
      checkAddrSPAligned, checkRegSPAligned, Memory.readSized, a, b, c, p, y,
      State.readReg64, State.writeReg, State.writeReg64, State.setPC, State.advancePC,
      RegFile.read, RegFile.write, firstRangeAddress, rangesOffset, site, offset, BitVec.add_assoc, rd]
  have adjust : (program base).evalInst instructions[47] c = d := by
    change (program base).evalInst (.addSubShift .W64 .SUB (g 9) (g 9) (g 4) .LSL 0) c = d
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64, subWord,
      a, b, c, d, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write, State.advancePC, State.setPC, site, offset, BitVec.add_assoc]
  have write : (program base).evalInst instructions[48] d = (shiftedFirst base s).cpu := by
    change (program base).evalInst (.stp .W64 .xzr (g 9) (.Offset (g 6) 0)) d = _
    have wr0 : s.cpu.mem.canWrite (s.cpu.regs.regs 0#5 + 424#64) 8 = true := writeFirst
    have wr8 : s.cpu.mem.canWrite (s.cpu.regs.regs 0#5 + 432#64) 8 = true := by
      simpa [firstRangeAddress, rangesOffset, offset, BitVec.add_assoc,
        State.readReg64, RegFile.read] using writeLast
    simp [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, a, b, c, d, p, y, shiftedFirst, storeRange,
      Memory.writeSized, wr0, wr8, State.setMem, State.writeReg64, State.readReg64,
      State.setPC, State.advancePC, RegFile.read, RegFile.write,
      firstRangeAddress, rangesOffset, site, offset, BitVec.add_assoc]
    congr 1
    funext r
    by_cases eq : r = 9#5 <;> simp [eq]
  have h44 := atStep (s := s) (t := {s with cpu := a}) (i := ⟨44, by decide⟩)
    img live pc (away _) adr rfl (o := plain base 44) (by simp [plain, observe, instructions, pc])
  have h45 := atStep (s := {s with cpu := a}) (t := {s with cpu := b}) (i := ⟨45, by decide⟩)
    img live rfl (away _) count rfl (o := plain base 45) rfl
  have h46 := atStep (s := {s with cpu := b}) (t := {s with cpu := c}) (i := ⟨46, by decide⟩)
    img live rfl (away _) load rfl
    (o := ⟨⟨.fetch, site base 46, 4⟩, [⟨.read, offset p 8, 8⟩], []⟩)
    (by simp [observe, instructions, evalAddrMode, a, b, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, offset])
  have h47 := atStep (s := {s with cpu := c}) (t := {s with cpu := d}) (i := ⟨47, by decide⟩)
    img live rfl (away _) adjust rfl (o := plain base 47) rfl
  have h48 := atStep (s := {s with cpu := d}) (t := shiftedFirst base s) (i := ⟨48, by decide⟩)
    img live rfl (away _) write rfl
    (o := ⟨⟨.fetch, site base 48, 4⟩, [⟨.write, p, 16⟩], []⟩)
    (by simp [observe, instructions, evalAddrMode, a, b, c, d, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write])
  exact chainAppend h44 (chainAppend h45 (chainAppend h46 (chainAppend h47 h48)))

def shiftIteration (base p : Word) : List Observation :=
  [plain base 52, plain base 53,
    ⟨⟨.fetch, site base 54, 4⟩, [⟨.write, p, 16⟩], []⟩, plain base 55]

def shiftedRegisters (base : Word) (s : State) : State :=
  let x := reg s.cpu 7 - reg s.cpu 4
  let y := reg s.cpu 9 - reg s.cpu 4
  let m := storeRange s.cpu.mem (reg s.cpu 6) x y
  let a := s.cpu.writeReg64 (g 7) x
  let b := a.writeReg64 (g 9) y
  {s with cpu := (b.setMem m).setPC (site base 49)}

theorem shiftCurrentRange {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 52) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (writeFirst : s.cpu.mem.canWrite (reg s.cpu 6) 8 = true)
    (writeLast : s.cpu.mem.canWrite (offset (reg s.cpu 6) 8) 8 = true)
    (apart : ∀ i j, i < 16 → j < 288 → offset (reg s.cpu 6) i ≠ offset base j) :
    Chain (step base stop) s (shiftIteration base (reg s.cpu 6)) (shiftedRegisters base s) := by
  let x := reg s.cpu 7 - reg s.cpu 4
  let y := reg s.cpu 9 - reg s.cpu 4
  let m := storeRange s.cpu.mem (reg s.cpu 6) x y
  let a := (s.cpu.writeReg64 (g 7) x).setPC (site base 53)
  let b := (a.writeReg64 (g 9) y).setPC (site base 54)
  let c := (b.setMem m).setPC (site base 55)
  have lower : (program base).evalInst instructions[52] s.cpu = a := by
    change (program base).evalInst (.addSubShift .W64 .SUB (g 7) (g 7) (g 4) .LSL 0) s.cpu = a
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      subWord, a, x, State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
      pc, site, offset, BitVec.add_assoc]
  have upper : (program base).evalInst instructions[53] a = b := by
    change (program base).evalInst (.addSubShift .W64 .SUB (g 9) (g 9) (g 4) .LSL 0) a = b
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      subWord, a, b, y, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write, State.advancePC, State.setPC, site, offset, BitVec.add_assoc]
  have store : (program base).evalInst instructions[54] b = c := by
    change (program base).evalInst (.stp .W64 (g 7) (g 9) (.Offset (g 6) 0)) b = c
    have wr0 : s.cpu.mem.canWrite (s.cpu.regs.regs 6#5) 8 = true := writeFirst
    have wr8 : s.cpu.mem.canWrite (s.cpu.regs.regs 6#5 + 8#64) 8 = true := writeLast
    simp [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, a, b, c, m, x, y, storeRange, Memory.writeSized, wr0, wr8,
      State.setMem, State.writeReg64, State.readReg64, State.setPC, State.advancePC,
      RegFile.read, RegFile.write, site, offset, BitVec.add_assoc]
  have back : (program base).evalInst instructions[55] c = (shiftedRegisters base s).cpu := by
    change (program base).evalInst (.b (-24)) c = _
    simp [Program.evalInst, execInstWithSvc, a, b, c, m, x, y, shiftedRegisters,
      State.setPC, State.writeReg64, State.setMem, site, offset, BitVec.add_assoc]
  have imgAfter := storeRangeImage img apart x y
  have h₀ := atStep (s := s) (t := {s with cpu := a}) (i := ⟨52, by decide⟩)
    img live pc (away _) lower rfl (o := plain base 52) (by simp [plain, observe, instructions, pc])
  have h₁ := atStep (s := {s with cpu := a}) (t := {s with cpu := b}) (i := ⟨53, by decide⟩)
    img live rfl (away _) upper rfl (o := plain base 53) rfl
  have h₂ := atStep (s := {s with cpu := b}) (t := {s with cpu := c}) (i := ⟨54, by decide⟩)
    img live rfl (away _) store rfl
    (o := ⟨⟨.fetch, site base 54, 4⟩, [⟨.write, reg s.cpu 6, 16⟩], []⟩)
    (by simp [observe, instructions, evalAddrMode, a, b, State.setPC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write])
  have h₃ := atStep (s := {s with cpu := c}) (t := shiftedRegisters base s) (i := ⟨55, by decide⟩)
    imgAfter live rfl (away _) back rfl (o := plain base 55) rfl
  exact chainAppend h₀ (chainAppend h₁ (chainAppend h₂ h₃))

def rangeTestPC (base : Word) (counter : Word) : Word :=
  if counter = 1 then site base 56 else site base 51

def countedRange (base : Word) (s : State) : State :=
  let counter := reg s.cpu 8
  let flags := (AddWithCarry64 counter (~~~1#64) true).2
  {s with cpu := (((s.cpu.writeReg64 (g 8) (counter-1)).setPState flags).setPC
    (rangeTestPC base counter))}

theorem rangeCounterStep {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 49) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop) :
    Chain (step base stop) s [plain base 49, plain base 50] (countedRange base s) := by
  let counter := reg s.cpu 8
  let flags := (AddWithCarry64 counter (~~~1#64) true).2
  let a := ((s.cpu.writeReg64 (g 8) (counter-1)).setPState flags).setPC (site base 50)
  have count : (program base).evalInst instructions[49] s.cpu = a := by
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
  have branch : (program base).evalInst instructions[50] a = (countedRange base s).cpu := by
    change (program base).evalInst (.bCond .EQ 24) a = _
    change (if ConditionHolds .EQ flags then a.setPC (a.pc + 24#64) else a.advancePC) = _
    rw [flag]
    by_cases done : reg s.cpu 8#5 = 1#64 <;>
      simp [a, countedRange, rangeTestPC, done, counter, flags,
        State.setPState, State.setPC, State.advancePC, site, offset, BitVec.add_assoc]
  have h₀ := atStep (s := s) (t := {s with cpu := a}) (i := ⟨49, by decide⟩)
    img live pc (away _) count rfl (o := plain base 49) (by simp [plain, observe, instructions, pc])
  have h₁ := atStep (s := {s with cpu := a}) (t := countedRange base s) (i := ⟨50, by decide⟩)
    img live rfl (away _) branch rfl (o := plain base 50) rfl
  exact chainAppend h₀ h₁

def nextRangeAddress (s : State) : Word := offset (reg s.cpu 6) 16

def loadedNextRange (base : Word) (s : State) : State :=
  let p := nextRangeAddress s
  let a := s.cpu.writeReg64 (g 6) p
  let b := a.writeReg64 (g 7) (s.cpu.mem.read64 p)
  let c := b.writeReg64 (g 9) (s.cpu.mem.read64 (offset p 8))
  {s with cpu := c.setPC (site base 52)}

theorem readNextRange {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 51) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (readFirst : s.cpu.mem.canRead (nextRangeAddress s) 8 = true)
    (readSecond : s.cpu.mem.canRead (offset (nextRangeAddress s) 8) 8 = true) :
    Chain (step base stop) s
      [⟨⟨.fetch, site base 51, 4⟩, [⟨.read, nextRangeAddress s, 16⟩], []⟩]
      (loadedNextRange base s) := by
  have load : (program base).evalInst instructions[51] s.cpu = (loadedNextRange base s).cpu := by
    change (program base).evalInst (.ldp .W64 false (g 7) (g 9) (.PreIndex (g 6) 16)) s.cpu = _
    have rd16 : s.cpu.mem.canRead (s.cpu.regs.read 6#5 + 16#64) 8 = true := readFirst
    have rd24 : s.cpu.mem.canRead (s.cpu.regs.read 6#5 + 24#64) 8 = true := by
      simpa [nextRangeAddress, offset, BitVec.add_assoc, State.readReg64] using readSecond
    simp [Program.evalInst, execInstWithSvc, execLdp, evalAddrMode, AddrMode.baseReg,
      checkAddrSPAligned, checkRegSPAligned, loadedNextRange, nextRangeAddress, Memory.readSized,
      rd16, rd24, State.readReg64, State.writeReg, State.writeReg64, State.setPC, State.advancePC,
      pc, site, offset, BitVec.add_assoc]
  apply atStep img live pc (away ⟨51, by decide⟩) load rfl
  simp [observe, instructions, evalAddrMode, nextRangeAddress, offset, pc]

end Quic.CrxCompact.ARM64
