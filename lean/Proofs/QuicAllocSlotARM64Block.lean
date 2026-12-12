import Proofs.QuicAllocSlotARM64Memory

namespace Quic.AllocSlot.ARM64

open Arm64 Registered

abbrev atReg (s : State) (r : BitVec 5) (v pc : Word) : State :=
  (s.writeReg64 (.gpr r) v).setPC pc

def loadCount (s : State) : Word := s.mem.read64 (reg s 1)
def loadStride (s : State) : Word := s.mem.read64 (reg s 2)

private theorem wordLoad (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (reg s b + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (reg s b + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

private theorem smallLoad (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (reg s b + off) 4 = true) :
    (program base).evalInst (.ldr .W32 .W32 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) ((s.mem.read32 (reg s b + off)).setWidth 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg,
    State.writeReg64]

private theorem noCarryAdd (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

private theorem subCarry (x y : Word) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

private theorem wordStore (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (reg s b + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write64 (reg s b + off) (reg s d))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]

private theorem smallStore (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (reg s b + off) 4 = true) :
    (program base).evalInst (.str .W32 (.gpr d) (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write32 (reg s b + off) ((reg s d).setWidth 32))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]

def preloadState (base : Word) (s : State) : State :=
  atReg (atReg (atReg s 1 (loadCount s) (base + 4)) 2 (loadStride s) (base + 8))
    4 (reg s 0) (base + 12)

theorem preload (base : Word) (s : State) (im : HasImage base s.mem) (live : s.status = .Running)
    (pc : s.pc = base) (readCount : s.mem.canRead (reg s 1) 8 = true)
    (readStride : s.mem.canRead (reg s 2) 8 = true) :
    Steps base [⟨base, 4, some (.read, reg s 1, 8)⟩,
      ⟨base + 4, 4, some (.read, reg s 2, 8)⟩, ⟨base + 8, 4, none⟩] s (preloadState base s) := by
  let p1 := atReg s 1 (loadCount s) (base + 4)
  let p2 := atReg p1 2 (loadStride s) (base + 8)
  have ev0 : observe base 0 s = ⟨base, 4, some (.read, reg s 1, 8)⟩ := by simp [observe]
  have ev1 : observe base 1 p1 = ⟨base + 4, 4, some (.read, reg s 2, 8)⟩ := by
    simp [observe, p1, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  have ev2 : observe base 2 p2 = ⟨base + 8, 4, none⟩ := rfl
  rw [← ev0, ← ev1, ← ev2]
  refine nextAt ⟨0, by decide⟩ im live (by simpa using pc) (u := p1) ?_ ?_
  · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) s = _
    rw [wordLoad base s 1 1 0 (by simpa using readCount)]
    simp [p1, loadCount, State.advancePC, State.setPC, State.writeReg64, pc]
  refine nextAt ⟨1, by decide⟩ im live rfl (u := p2) ?_ ?_
  · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0)) p1 = _
    have same : reg p1 2 = reg s 2 := by
      simp [p1, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
    rw [wordLoad base p1 2 2 0 (by simpa [same] using readStride)]
    rw [same]
    simp [p1, p2, loadStride, State.advancePC, State.setPC, State.writeReg64, BitVec.add_assoc]
  refine nextAt ⟨2, by decide⟩ (s := p2) im live rfl ?_ (.nil _)
  change (program base).evalInst (.logicalShift .W64 .ORR (.gpr 4) .xzr (.gpr 0) .LSL 0) p2 = _
  simp [Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64, preloadState, p2, p1,
    State.advancePC, State.setPC, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    RegFile.read, RegFile.write, BitVec.add_assoc]


def usedWord (s : State) : BitVec 32 := s.mem.read32 (reg s 4 + 4)

def skipState (base : Word) (s : State) : State :=
  atReg (atReg (atReg s 5 (usedWord s |>.setWidth 64) (base + 20))
    4 (reg s 4 + reg s 2) (base + 28)) 1 (reg s 1 - 1) (base + 12)

def freeState (base : Word) (s : State) : State :=
  atReg s 5 0 (base + 36)

private theorem enterScan (base : Word) (s : State) (im : HasImage base s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 12) (count : reg s 1 ≠ 0)
    (read : s.mem.canRead (reg s 4 + 4) 4 = true) :
    Steps base [⟨base + 12, 4, none⟩, ⟨base + 16, 4, some (.read, reg s 4 + 4, 4)⟩]
      s (atReg s 5 ((usedWord s).setWidth 64) (base + 20)) := by
  let s1 := s.setPC (base + 16)
  have ev0 : observe base 3 s = ⟨base + 12, 4, none⟩ := rfl
  have ev1 : observe base 4 s1 = ⟨base + 16, 4, some (.read, reg s 4 + 4, 4)⟩ := rfl
  rw [← ev0, ← ev1]
  refine nextAt ⟨3, by decide⟩ im live pc (u := s1) ?_ ?_
  · change (program base).evalInst (.cbz .W64 false (.gpr 1) 76) s = s1
    change s.readReg64 (.gpr 1#5) ≠ 0#64 at count
    simp [Program.evalInst, execInstWithSvc, State.readReg, count, pc, s1, State.advancePC,
      State.setPC, BitVec.add_assoc]
  refine nextAt ⟨4, by decide⟩ (s := s1) im live rfl ?_ (.nil _)
  change (program base).evalInst (.ldr .W32 .W32 false (.gpr 5) (.Offset (.gpr 4) 4)) s1 = _
  rw [smallLoad base s1 5 4 4 read]
  simp [s1, usedWord, State.readReg64, State.advancePC, State.setPC, State.writeReg64, BitVec.add_assoc]

theorem scanSkip (base : Word) (s : State) (im : HasImage base s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 12) (count : reg s 1 ≠ 0)
    (read : s.mem.canRead (reg s 4 + 4) 4 = true) (used : usedWord s ≠ 0) :
    Steps base [⟨base + 12, 4, none⟩, ⟨base + 16, 4, some (.read, reg s 4 + 4, 4)⟩,
      ⟨base + 20, 4, none⟩, ⟨base + 24, 4, none⟩, ⟨base + 28, 4, none⟩, ⟨base + 32, 4, none⟩]
      s (skipState base s) := by
  let s2 := atReg s 5 ((usedWord s).setWidth 64) (base + 20)
  let s3 := s2.setPC (base + 24)
  let s4 := atReg s3 4 (reg s 4 + reg s 2) (base + 28)
  let s5 := atReg s4 1 (reg s 1 - 1) (base + 32)
  have prefixRun := enterScan base s im live pc count read
  apply steps_append prefixRun
  change Steps base [observe base 5 s2, observe base 6 s3, observe base 7 s4,
    observe base 8 s5] s2 (skipState base s)
  refine nextAt ⟨5, by decide⟩ (s := s2) im live rfl (u := s3) ?_ ?_
  · change (program base).evalInst (.cbz .W32 false (.gpr 5) 16) s2 = s3
    have bad : ((usedWord s).setWidth 64 : Word) ≠ 0#64 := by
      intro eq
      have e := congrArg (BitVec.setWidth 32) eq
      exact used (by simpa using e)
    simp [Program.evalInst, execInstWithSvc, State.readReg, State.readReg32, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, s2, s3, State.advancePC, State.setPC,
      BitVec.add_assoc, bad]
  refine nextAt ⟨6, by decide⟩ (s := s3) im live rfl (u := s4) ?_ ?_
  · change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 4) (.gpr 4) (.gpr 2) .LSL 0) s3 = s4
    simp [Program.evalInst, execInstWithSvc, evalAddSub, noCarryAdd, shiftVal, shift64, State.readReg,
      State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write, s2, s3, s4,
      State.advancePC, State.setPC, BitVec.add_assoc]
  refine nextAt ⟨7, by decide⟩ (s := s4) im live rfl (u := s5) ?_ ?_
  · change (program base).evalInst (.addSubImm .W64 .SUB (.gpr 1) (.gpr 1) 1 false) s4 = s5
    have carry (a : Word) : (AddWithCarry64 a 18446744073709551614#64 true).1 = a - 1 :=
      subCarry a 1
    simp [Program.evalInst, execInstWithSvc, evalAddSub, carry, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, RegFile.read, RegFile.write, s2, s3, s4, s5,
      State.advancePC, State.setPC, BitVec.add_assoc]
  refine nextAt ⟨8, by decide⟩ (s := s5) im live rfl ?_ (.nil _)
  change (program base).evalInst (.b (-20)) s5 = skipState base s
  simp [Program.evalInst, execInstWithSvc, s2, s3, s4, s5, skipState, State.setPC, State.writeReg64, BitVec.add_assoc]

theorem scanFree (base : Word) (s : State) (im : HasImage base s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 12) (count : reg s 1 ≠ 0)
    (read : s.mem.canRead (reg s 4 + 4) 4 = true) (free : usedWord s = 0) :
    Steps base [⟨base + 12, 4, none⟩, ⟨base + 16, 4, some (.read, reg s 4 + 4, 4)⟩,
      ⟨base + 20, 4, none⟩] s (freeState base s) := by
  apply steps_append (enterScan base s im live pc count read)
  let s2 := atReg s 5 ((usedWord s).setWidth 64) (base + 20)
  change Steps base [observe base 5 s2] s2 (freeState base s)
  refine nextAt ⟨5, by decide⟩ (s := s2) im live rfl ?_ (.nil _)
  change (program base).evalInst (.cbz .W32 false (.gpr 5) 16) s2 = _
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.readReg32, State.readReg64,
    State.writeReg64, RegFile.read, RegFile.write, s2, freeState, State.setPC, free, BitVec.add_assoc]

def failedState (s : State) : State := atReg s 0 1 (reg s 30)

theorem scanFull (base : Word) (s : State) (im : HasImage base s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 12) (count : reg s 1 = 0) :
    Steps base [⟨base + 12, 4, none⟩, ⟨base + 88, 4, none⟩, ⟨base + 92, 4, none⟩]
      s (failedState s) := by
  let s1 := s.setPC (base + 88)
  let s2 := atReg s1 0 1 (base + 92)
  change Steps base [observe base 3 s, observe base 22 s1, observe base 23 s2] s (failedState s)
  refine nextAt ⟨3, by decide⟩ im live pc (u := s1) ?_ ?_
  · change (program base).evalInst (.cbz .W64 false (.gpr 1) 76) s = s1
    change s.readReg64 (.gpr 1#5) = 0#64 at count
    simp [Program.evalInst, execInstWithSvc, State.readReg, count, pc, s1, State.setPC,
      BitVec.add_assoc]
  refine nextAt ⟨22, by decide⟩ (s := s1) im live rfl (u := s2) ?_ ?_
  · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 1 0) s1 = s2
    simp [Program.evalInst, execInstWithSvc, s1, s2, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, BitVec.add_assoc]
  refine nextAt ⟨23, by decide⟩ (s := s2) im live rfl ?_ (.nil _)
  change (program base).evalInst (.ret (.gpr 30)) s2 = failedState s
  simp [Program.evalInst, execInstWithSvc, s1, s2, failedState, State.setPC, State.readReg64,
    State.writeReg64, RegFile.read, RegFile.write]


def nextGen (s : State) : BitVec 32 := s.mem.read32 (reg s 4) + 1

def headerMemory (s : State) : Memory :=
  (s.mem.write32 (reg s 4) (nextGen s)).write32 (reg s 4 + 4) 1

def headerState (base : Word) (s : State) : State :=
  atReg (s.setMem (headerMemory s)) 5 1 (base + 56)

private theorem noCarryAdd32 (a b : BitVec 32) : (AddWithCarry32 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry32, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 33), Nat.add_comm]

theorem writeHeader (base : Word) (s : State) (im : HasImage base s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 36)
    (read : s.mem.canRead (reg s 4) 4 = true)
    (writeGen : s.mem.canWrite (reg s 4) 4 = true)
    (writeUsed : s.mem.canWrite (reg s 4 + 4) 4 = true)
    (apartGen : CodeApart base (reg s 4) 4) :
    Steps base [⟨base + 36, 4, some (.read, reg s 4, 4)⟩, ⟨base + 40, 4, none⟩,
      ⟨base + 44, 4, some (.write, reg s 4, 4)⟩,
      ⟨base + 48, 4, none⟩, ⟨base + 52, 4, some (.write, reg s 4 + 4, 4)⟩]
      s (headerState base s) := by
  let s1 := atReg s 5 ((s.mem.read32 (reg s 4)).setWidth 64) (base + 40)
  let s2 := atReg s1 5 ((nextGen s).setWidth 64) (base + 44)
  let s3 := (s2.setMem (s.mem.write32 (reg s 4) (nextGen s))).setPC (base + 48)
  let s4 := atReg s3 5 1 (base + 52)
  have r5 (s : State) (v p : Word) : reg (atReg s 5#5 v p) 4#5 = reg s 4#5 := by
    simp [State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  have obs11 : observe base 11 s2 = ⟨base + 44, 4, some (.write, reg s 4, 4)⟩ := by
    simp [observe, s2, s1, r5]
  have obs13 : observe base 13 s4 = ⟨base + 52, 4, some (.write, reg s 4 + 4, 4)⟩ := by
    change observe base 13 s4 = _
    simp [observe, s4, r5]
    change reg s2 4#5 = reg s 4#5
    simp [s2, s1, r5]
  rw [← obs11, ← obs13]
  change Steps base [observe base 9 s, observe base 10 s1, observe base 11 s2, observe base 12 s3,
    observe base 13 s4] s (headerState base s)
  refine nextAt ⟨9, by decide⟩ im live pc (u := s1) ?_ ?_
  · change (program base).evalInst (.ldr .W32 .W32 false (.gpr 5) (.Offset (.gpr 4) 0)) s = _
    rw [smallLoad base s 5 4 0 (by simpa using read)]
    simp [s1, State.advancePC, State.setPC, State.writeReg64, pc, BitVec.add_assoc]
  refine nextAt ⟨10, by decide⟩ (s := s1) im live rfl (u := s2) ?_ ?_
  · change (program base).evalInst (.addSubImm .W32 .ADD (.gpr 5) (.gpr 5) 1 false) s1 = _
    simp [Program.evalInst, execInstWithSvc, evalAddSub, noCarryAdd32, State.readReg,
      State.readReg64, State.readReg32, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write, s1, s2, nextGen, State.advancePC, State.setPC, BitVec.add_assoc]
  refine nextAt ⟨11, by decide⟩ (s := s2) im live rfl (u := s3) ?_ ?_
  · change (program base).evalInst (.str .W32 (.gpr 5) (.Offset (.gpr 4) 0)) s2 = _
    have a : reg s2 4#5 = reg s 4#5 := by simp [s2, s1, r5]
    rw [smallStore base s2 5 4 0 (by simpa [a] using writeGen)]
    simp [s1, s2, s3, State.readReg64, State.writeReg64, State.advancePC, State.setPC, State.setMem,
      RegFile.read, RegFile.write, BitVec.add_assoc]
  have imageGen := image_write32 im apartGen (nextGen s)
  refine nextAt ⟨12, by decide⟩ (s := s3) imageGen live rfl (u := s4) ?_ ?_
  · change (program base).evalInst (.moveWide .W32 .MOVZ (.gpr 5) 1 0) s3 = _
    simp [Program.evalInst, execInstWithSvc, s3, s4, State.advancePC, State.setPC, State.setMem,
      State.writeReg, State.writeReg64, BitVec.add_assoc]
  refine nextAt ⟨13, by decide⟩ (s := s4) imageGen live rfl ?_ (.nil _)
  change (program base).evalInst (.str .W32 (.gpr 5) (.Offset (.gpr 4) 4)) s4 = _
  have a : reg s4 4#5 = reg s 4#5 := by
    rw [show reg s4 4#5 = reg s2 4#5 from r5 s3 1 (base + 52)]
    simp [s2, s1, r5]
  have writable : s4.mem.canWrite (reg s4 4 + 4) 4 = true := by
    change (s.mem.write32 (reg s 4) (nextGen s)).canWrite (reg s4 4#5 + 4) 4 = true
    rw [a, writable_write32]
    exact writeUsed
  rw [smallStore base s4 5 4 4 writable]
  simp [s1, s2, s3, s4, headerState, headerMemory, State.readReg64, State.writeReg64,
    State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write, BitVec.add_assoc]
  funext i
  by_cases h : i = 5#5 <;> simp [h]


def clearAddress (s : State) : Word := reg s 4 + (reg s 2 - 8)
def clearMemory (s : State) : Memory := s.mem.write64 (clearAddress s) 0
def clearFlags (s : State) : PState := (AddWithCarry64 (reg s 2 - 8) (~~~(8#64)) true).2
def clearNext (base : Word) (s : State) : Word := if reg s 2 - 8 = 8 then base + 72 else base + 56

def clearState (base : Word) (s : State) : State :=
  (atReg (s.setMem (clearMemory s)) 2 (reg s 2 - 8) (clearNext base s)).setPState (clearFlags s)

private theorem clearStore (base : Word) (s : State)
    (allowed : s.mem.canWrite (reg s 4 + reg s 2) 8 = true) :
    (program base).evalInst (.str .X64 .xzr (.RegOffset (.gpr 4) (.gpr 2) .UXTX 0)) s =
      (s.setMem (s.mem.write64 (reg s 4 + reg s 2) 0)).advancePC := by
  change s.mem.canWrite (s.regs.read 4#5 + s.regs.read 2#5) 8 = true at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, extendVal, State.readReg64, allowed]

private theorem compareZero (n : Word) :
    (AddWithCarry64 n (~~~(8#64)) true).2.z = (n == 8#64) := by
  change ((AddWithCarry64 n (~~~(8#64)) true).1 == 0#64) = _
  rw [subCarry]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have h' : n - 8#64 + 8#64 = 8#64 := by rw [h, BitVec.zero_add]
    rwa [BitVec.sub_add_cancel] at h'
  · intro h
    simp [h]

theorem clearOne (base : Word) (s : State) (im : HasImage base s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 56)
    (allowed : s.mem.canWrite (clearAddress s) 8 = true)
    (apart : CodeApart base (clearAddress s) 8) :
    Steps base [⟨base + 56, 4, none⟩, ⟨base + 60, 4, some (.write, clearAddress s, 8)⟩,
      ⟨base + 64, 4, none⟩, ⟨base + 68, 4, none⟩] s (clearState base s) := by
  let s1 := atReg s 2 (reg s 2 - 8) (base + 60)
  let s2 := (s1.setMem (clearMemory s)).setPC (base + 64)
  let s3 := (s2.setPState (clearFlags s)).setPC (base + 68)
  have h1 : reg s1 4 + reg s1 2 = clearAddress s := by
    simp [s1, clearAddress, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  rw [← h1]
  change Steps base [observe base 14 s, observe base 15 s1, observe base 16 s2, observe base 17 s3]
    s (clearState base s)
  refine nextAt ⟨14, by decide⟩ im live pc (u := s1) ?_ ?_
  · change (program base).evalInst (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) s = _
    have carry (a : Word) : (AddWithCarry64 a 18446744073709551607#64 true).1 = a - 8 :=
      subCarry a 8
    simp [Program.evalInst, execInstWithSvc, evalAddSub, carry, State.readReg, s1,
      State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, BitVec.add_assoc]
  refine nextAt ⟨15, by decide⟩ (s := s1) im live rfl (u := s2) ?_ ?_
  · change (program base).evalInst (.str .X64 .xzr (.RegOffset (.gpr 4) (.gpr 2) .UXTX 0)) s1 = _
    rw [clearStore base s1 (by rwa [h1]), h1]
    simp [ s1, s2, clearMemory, State.advancePC, State.setPC, State.setMem, State.writeReg64,
      BitVec.add_assoc]
  have newImage := image_write64 im apart 0
  refine nextAt ⟨16, by decide⟩ (s := s2) newImage live rfl (u := s3) ?_ ?_
  · change (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) s2 = _
    simp [Program.evalInst, execInstWithSvc, evalAddSub, s1, s2, s3, clearFlags, State.readReg,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setMem,
      State.setPState, RegFile.read, RegFile.write, BitVec.add_assoc]
  refine nextAt ⟨17, by decide⟩ (s := s3) newImage live rfl ?_ (.nil _)
  change (program base).evalInst (.bCond .NE (-12)) s3 = _
  have z : s3.pstate.z = (reg s 2 - 8 == 8#64) := compareZero (reg s 2 - 8)
  unfold Program.evalInst execInstWithSvc ConditionHolds
  simp only [z]
  by_cases stop : reg s 2#5 - 8#64 = 8#64
  · simp [stop, s1, s2, s3, clearState, clearNext, State.advancePC, State.setPC, State.setPState,
      State.setMem, State.writeReg64, BitVec.add_assoc]
  · simp [stop, s1, s2, s3, clearState, clearNext, State.setPC, State.setPState,
      State.setMem, State.writeReg64, BitVec.add_assoc]

def finishMemory (s : State) : Memory := s.mem.write64 (reg s 3) (reg s 4 - reg s 0)
def finishState (s : State) : State :=
  atReg (atReg (s.setMem (finishMemory s)) 4 (reg s 4 - reg s 0) s.pc) 0 0 (reg s 30)

theorem finish (base : Word) (s : State) (im : HasImage base s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 72)
    (allowed : s.mem.canWrite (reg s 3) 8 = true) (apart : CodeApart base (reg s 3) 8) :
    Steps base [⟨base + 72, 4, none⟩, ⟨base + 76, 4, some (.write, reg s 3, 8)⟩,
      ⟨base + 80, 4, none⟩, ⟨base + 84, 4, none⟩] s (finishState s) := by
  let s1 := atReg s 4 (reg s 4 - reg s 0) (base + 76)
  let s2 := (s1.setMem (finishMemory s)).setPC (base + 80)
  let s3 := atReg s2 0 0 (base + 84)
  have a : reg s1 3#5 = reg s 3#5 := by
    simp [s1, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  have E : observe base 19 s1 = ⟨base + 76, 4, some (.write, reg s 3, 8)⟩ := by simp [observe, a]
  rw [← E]
  change Steps base [observe base 18 s, observe base 19 s1, observe base 20 s2, observe base 21 s3]
    s (finishState s)
  refine nextAt ⟨18, by decide⟩ im live pc (u := s1) ?_ ?_
  · change (program base).evalInst (.addSubShift .W64 .SUB (.gpr 4) (.gpr 4) (.gpr 0) .LSL 0) s = _
    simp [Program.evalInst, execInstWithSvc, evalAddSub, subCarry, shiftVal, shift64, s1, State.readReg,
      State.writeReg, State.writeReg64, State.advancePC, State.setPC, pc, BitVec.add_assoc]
  refine nextAt ⟨19, by decide⟩ (s := s1) im live rfl (u := s2) ?_ ?_
  · change (program base).evalInst (.str .X64 (.gpr 4) (.Offset (.gpr 3) 0)) s1 = _
    rw [wordStore base s1 4 3 0 (by simpa [a] using allowed)]
    simp [s1, s2, finishMemory, State.readReg64, State.writeReg64, State.advancePC, State.setPC,
      State.setMem, RegFile.read, RegFile.write, BitVec.add_assoc]
  have nextImage := image_write64 im apart (reg s 4 - reg s 0)
  refine nextAt ⟨20, by decide⟩ (s := s2) nextImage live rfl (u := s3) ?_ ?_
  · change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s2 = _
    simp [Program.evalInst, execInstWithSvc, s2, s3, State.writeReg, State.advancePC, State.setPC,
      State.setMem, State.writeReg64, BitVec.add_assoc]
  refine nextAt ⟨21, by decide⟩ (s := s3) nextImage live rfl ?_ (.nil _)
  change (program base).evalInst (.ret (.gpr 30)) s3 = _
  simp [Program.evalInst, execInstWithSvc, finishState, s1, s2, s3, State.readReg64, State.setPC,
    State.setMem, State.writeReg64, RegFile.read, RegFile.write]

end Quic.AllocSlot.ARM64
