import Models.QuicRecordAtARM64
import Requirements.QuicRecordAtARM64Equal
import Proofs.QuicRecordAtReference

namespace Quic.RecordAt.ARM64

open Arm64

theorem decode_image : words.map decode = instructions.map some := by
  decide +kernel

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_image
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

theorem step_instruction {base : BitVec 64} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (i : Fin words.length)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s
      ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply Step.exec running
  rw [pc]
  exact fetch_instruction loaded i

abbrev Word := BitVec 64

theorem wordLoad (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (s.readReg64 (.gpr b) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

theorem wordStore (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr b) + off) (s.readReg64 (.gpr d)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]

def compareFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem compareCarry (a b : Word) : (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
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

theorem noCarryAdd (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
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



theorem addExec (base : Word) (s : State) (d a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .ADD (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
    (s.writeReg64 (.gpr d) (s.readReg64 (.gpr a) + s.readReg64 (.gpr b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, noCarryAdd]

theorem subExec (base : Word) (s : State) (d a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
    (((s.writeReg64 (.gpr d) (s.readReg64 (.gpr a) - s.readReg64 (.gpr b)))).setPState
      (compareFlags (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, State.setPState, compareFlags, subCarry]

theorem selectExec (base : Word) (s : State) :
    (program base).evalInst (.condSelect .W64 .CSEL (.gpr 3) (.gpr 4) (.gpr 3) .CS) s =
    (s.writeReg64 (.gpr 3)
      (if s.pstate.c then s.readReg64 (.gpr 4) else s.readReg64 (.gpr 3))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, ConditionHolds]

theorem shiftExec (base : Word) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM (.gpr 3) (.gpr 3) 57 56) s =
    (s.writeReg64 (.gpr 3) (s.readReg64 (.gpr 3) <<< (7 : Nat))).advancePC := rfl

theorem setStatusExec (base : Word) (s : State) :
    (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) s =
    (s.writeReg64 (.gpr 0) 0).advancePC := rfl

theorem returnExec (base : Word) (s : State) :
    (program base).evalInst (.ret (.gpr 30)) s = s.setPC (s.readReg64 (.gpr 30)) := rfl

theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 48 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 12 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells address = m.cells address := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec address 4 = true ∧
    (m.write8 pointer byte).read32 address = words[i.val]
  have sameExec : (m.write8 pointer byte).canExec address 4 = m.canExec address 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have sameWord : (m.write8 pointer byte).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

/-- An eight-byte output store preserves every instruction word when the
output is separated from all 48 code bytes. -/
theorem preserveImage64 {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 48 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (value : BitVec 64) : HasImage base (m.write64 pointer value) := by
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


private def regAdvance (s : State) (r : BitVec 5) (v : Word) :=
  (s.writeReg64 (.gpr r) v).advancePC

private def ringWord (s : State) (off : Word) :=
  s.mem.read64 (s.readReg64 (.gpr 0) + off)

private def indexWord (s : State) := s.mem.read64 (s.readReg64 (.gpr 1))
private def sumWord (s : State) := ringWord s 0x8a0 + indexWord s
private def slotWord (s : State) :=
  if (sumWord s).toNat < (ringWord s 0x898).toNat then sumWord s
  else sumWord s - ringWord s 0x898

private def p1 (s : State) := regAdvance s 3 (ringWord s 0x8a0)
private def p2 (s : State) := regAdvance (p1 s) 4 (indexWord s)
private def p3 (s : State) := regAdvance (p2 s) 3 (sumWord s)
private def p4 (s : State) := regAdvance (p3 s) 4 (ringWord s 0x898)
private def p5 (s : State) :=
  (regAdvance (p4 s) 4 (sumWord s - ringWord s 0x898)).setPState
    (compareFlags (sumWord s) (ringWord s 0x898))
private def p6 (s : State) := regAdvance (p5 s) 3 (slotWord s)
private def p7 (s : State) := regAdvance (p6 s) 3 (slotWord s <<< (7 : Nat))
private def p8 (s : State) := regAdvance (p7 s) 4 (ringWord s 0x890)
private def p9 (s : State) :=
  regAdvance (p8 s) 3 (ringWord s 0x890 + (slotWord s <<< (7 : Nat)))
private def p10 (s : State) :=
  ((p9 s).setMem (s.mem.write64 (s.readReg64 (.gpr 2))
    (ringWord s 0x890 + (slotWord s <<< (7 : Nat))))).advancePC
private def p11 (s : State) := regAdvance (p10 s) 0 0
private def p12 (s : State) := (p11 s).setPC (s.readReg64 (.gpr 30))

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000

private theorem prefix_next (base : Word) (s : State) (i : Fin words.length) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt))
      (executePrefix base s i.val) = executePrefix base s (i.val + 1) := by
  have bound : i.val < 12 := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [executePrefix, instructions, h]

private theorem prefix1 (base : Word) (s : State) (e : EqualEntry base s) :
    executePrefix base s 1 = p1 s := by
  rw [← prefix_next base s ⟨0, by decide⟩]
  change (program base).evalInst (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 0x8a0)) (s) = _
  rw [wordLoad base _ 3 0 0x8a0 (by simpa [p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write] using e.readHead)]
  simp [p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write, ringWord, indexWord, sumWord]

private theorem prefix2 (base : Word) (s : State) (e : EqualEntry base s) :
    executePrefix base s 2 = p2 s := by
  rw [← prefix_next base s ⟨1, by decide⟩]
  rw [prefix1 base s e]
  change (program base).evalInst (.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 1) 0)) (p1 s) = _
  rw [wordLoad base _ 4 1 0 (by simpa [p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write] using e.readIndex)]
  simp [p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write, ringWord, indexWord, sumWord]

private theorem prefix3 (base : Word) (s : State) (e : EqualEntry base s) :
    executePrefix base s 3 = p3 s := by
  rw [← prefix_next base s ⟨2, by decide⟩]
  rw [prefix2 base s e]
  change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 3) (.gpr 3) (.gpr 4) .LSL 0) (p2 s) = _
  rw [addExec]
  simp [p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write, ringWord, indexWord, sumWord]

private theorem prefix4 (base : Word) (s : State) (e : EqualEntry base s) :
    executePrefix base s 4 = p4 s := by
  rw [← prefix_next base s ⟨3, by decide⟩]
  rw [prefix3 base s e]
  change (program base).evalInst (.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 0x898)) (p3 s) = _
  rw [wordLoad base _ 4 0 0x898 (by simpa [p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write] using e.readCapacity)]
  simp [p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write, ringWord, indexWord, sumWord]

private theorem prefix5 (base : Word) (s : State) (e : EqualEntry base s) :
    executePrefix base s 5 = p5 s := by
  rw [← prefix_next base s ⟨4, by decide⟩]
  rw [prefix4 base s e]
  change (program base).evalInst (.addSubShift .W64 .SUBS (.gpr 4) (.gpr 3) (.gpr 4) .LSL 0) (p4 s) = _
  rw [subExec]
  simp [p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write, ringWord, indexWord, sumWord]

private theorem prefix6 (base : Word) (s : State) (e : EqualEntry base s) :
    executePrefix base s 6 = p6 s := by
  rw [← prefix_next base s ⟨5, by decide⟩]
  rw [prefix5 base s e]
  change (program base).evalInst (.condSelect .W64 .CSEL (.gpr 3) (.gpr 4) (.gpr 3) .CS) (p5 s) = _
  rw [selectExec]
  change regAdvance (p5 s) 3 (if (p5 s).pstate.c then (p5 s).readReg64 (.gpr 4)
    else (p5 s).readReg64 (.gpr 3)) = p6 s
  have v3 : (p5 s).readReg64 (.gpr 3) = sumWord s := by
    simp [p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64,
      State.advancePC, State.setPState, RegFile.read, RegFile.write]
  have v4 : (p5 s).readReg64 (.gpr 4) = sumWord s - ringWord s 0x898 := by
    simp [p5, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
      State.setPState, RegFile.read, RegFile.write]
  have carry : (p5 s).pstate.c = decide ((ringWord s 0x898).toNat ≤ (sumWord s).toNat) :=
    compareCarry _ _
  rw [v3, v4, carry]
  unfold p6 slotWord
  by_cases h : (sumWord s).toNat < (ringWord s 0x898).toNat
  · simp only [decide_eq_true_eq, if_pos h, if_neg (Nat.not_le_of_gt h)]
  · simp only [decide_eq_true_eq, if_neg h, if_pos (Nat.le_of_not_gt h)]

private theorem prefix7 (base : Word) (s : State) (e : EqualEntry base s) :
    executePrefix base s 7 = p7 s := by
  rw [← prefix_next base s ⟨6, by decide⟩]
  rw [prefix6 base s e]
  change (program base).evalInst (.bitfield .W64 .UBFM (.gpr 3) (.gpr 3) 57 56) (p6 s) = _
  rw [shiftExec]
  simp [p7, p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write, ringWord, indexWord, sumWord]

private theorem prefix8 (base : Word) (s : State) (e : EqualEntry base s) :
    executePrefix base s 8 = p8 s := by
  rw [← prefix_next base s ⟨7, by decide⟩]
  rw [prefix7 base s e]
  change (program base).evalInst (.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 0x890)) (p7 s) = _
  rw [wordLoad base _ 4 0 0x890 (by simpa [p8, p7, p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write] using e.readBase)]
  simp [p8, p7, p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write, ringWord, indexWord, sumWord]

private theorem prefix9 (base : Word) (s : State) (e : EqualEntry base s) :
    executePrefix base s 9 = p9 s := by
  rw [← prefix_next base s ⟨8, by decide⟩]
  rw [prefix8 base s e]
  change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 3) (.gpr 4) (.gpr 3) .LSL 0) (p8 s) = _
  rw [addExec]
  simp [p9, p8, p7, p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write, ringWord, indexWord, sumWord]

private theorem prefix10 (base : Word) (s : State) (e : EqualEntry base s) :
    executePrefix base s 10 = p10 s := by
  rw [← prefix_next base s ⟨9, by decide⟩]
  rw [prefix9 base s e]
  change (program base).evalInst (.str .X64 (.gpr 3) (.Offset (.gpr 2) 0)) (p9 s) = _
  rw [wordStore base _ 3 2 0 (by simpa [p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write] using e.writable)]
  simp [p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write, ringWord, indexWord, sumWord]

private theorem prefix11 (base : Word) (s : State) (e : EqualEntry base s) :
    executePrefix base s 11 = p11 s := by
  rw [← prefix_next base s ⟨10, by decide⟩]
  rw [prefix10 base s e]
  change (program base).evalInst (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (p10 s) = _
  rw [setStatusExec]
  simp [p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write, ringWord, indexWord, sumWord]

private theorem prefix12 (base : Word) (s : State) (e : EqualEntry base s) :
    executePrefix base s 12 = p12 s := by
  rw [← prefix_next base s ⟨11, by decide⟩]
  rw [prefix11 base s e]
  change (program base).evalInst (.ret (.gpr 30)) (p11 s) = _
  rw [returnExec]
  simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC,
    State.setPState, State.setMem, State.setPC, RegFile.read, RegFile.write, ringWord, indexWord, sumWord]

private theorem read8_write8_ne (m : Memory) (pointer address : BitVec 64) (value : BitVec 8)
    (outside : address ≠ pointer) : (m.write8 pointer value).read8 address = m.read8 address := by
  simp [Memory.read8, Memory.write8, outside]

/-- Writing a 64-bit output does not alter any byte outside its eight-byte span. -/
theorem write64_frame (m : Memory) (pointer address value : BitVec 64)
    (outside : ∀ i, i < 8 → address ≠ pointer + BitVec.ofNat 64 i) :
    (m.write64 pointer value).read8 address = m.read8 address := by
  simp only [Memory.write64, BitVec.add_zero]
  rw [read8_write8_ne _ _ _ _ (by simpa using outside 7 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 6 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 5 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 4 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 3 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 2 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 1 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 0 (by decide))]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
theorem read64_write64 (m : Memory) (p v : BitVec 64) : (m.write64 p v).read64 p = v := by
  simp only [Memory.read64, Memory.write64, Memory.read8, Memory.write8]
  simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.getElem_append, BitVec.getElem_extractLsb']
  all_goals repeat (rw [BitVec.getElem_append]; simp)
  all_goals simp [BitVec.getElem_extractLsb']



private theorem written_reference (s : State) {base : Word} (e : EqualEntry base s) :
    ringWord s 0x890 + (slotWord s <<< (7 : Nat)) = referenceValue s :=
  offset_oneWrap _ _ _ _ e.fields

private theorem prefixFacts (base : Word) (s : State) (e : EqualEntry base s)
    (i : Fin words.length) :
    let t := executePrefix base s i.val
    HasImage base t.mem ∧ t.status = .Running ∧
    t.pc = base + BitVec.ofNat 64 (4 * i.val) ∧
    (i.val < 10 → t.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
      t.readReg64 (.gpr 1) = s.readReg64 (.gpr 1) ∧
      t.readReg64 (.gpr 2) = s.readReg64 (.gpr 2)) := by
  have bound : i.val < 12 := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h
  · simpa [h, executePrefix, e.running, e.pc] using e.image
  · simp only [h, prefix1 base s e]
    simp [p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, State.setPC, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, e.running, e.image]
  · simp only [h, prefix2 base s e]
    simp [p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, State.setPC, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, e.running, e.image]
  · simp only [h, prefix3 base s e]
    simp [p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, State.setPC, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, e.running, e.image]
  · simp only [h, prefix4 base s e]
    simp [p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, State.setPC, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, e.running, e.image]
  · simp only [h, prefix5 base s e]
    simp [p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, State.setPC, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, e.running, e.image]
  · simp only [h, prefix6 base s e]
    simp [p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, State.setPC, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, e.running, e.image]
  · simp only [h, prefix7 base s e]
    simp [p7, p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, State.setPC, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, e.running, e.image]
  · simp only [h, prefix8 base s e]
    simp [p8, p7, p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, State.setPC, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, e.running, e.image]
  · simp only [h, prefix9 base s e]
    simp [p9, p8, p7, p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, State.setPC, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, e.running, e.image]
  · simp only [h, prefix10 base s e]
    have image := preserveImage64 e.image e.outputCode
      (ringWord s 2192#64 + (slotWord s <<< (7 : Nat)))
    change HasImage base (s.mem.write64 (s.regs.regs 2#5)
      (ringWord s 2192#64 + (slotWord s <<< (7 : Nat)))) at image
    simp [p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, State.setPC, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, e.running, image]
  · simp only [h, prefix11 base s e]
    have image := preserveImage64 e.image e.outputCode
      (ringWord s 2192#64 + (slotWord s <<< (7 : Nat)))
    change HasImage base (s.mem.write64 (s.regs.regs 2#5)
      (ringWord s 2192#64 + (slotWord s <<< (7 : Nat)))) at image
    simp [p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, regAdvance, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, State.setPC, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, e.running, image]

private theorem reached (base : Word) (s : State) (e : EqualEntry base s) :
    CountedSteps (program base) 12 s (executeDecoded base s) := by
  have one (i : Fin words.length) :
      Step (program base) (executePrefix base s i.val) (executePrefix base s (i.val + 1)) := by
    have facts := prefixFacts base s e i
    rw [← prefix_next base s i]
    exact step_instruction facts.1 facts.2.1 i facts.2.2.1
  change CountedSteps (program base) 12 (executePrefix base s 0) (executePrefix base s 12)
  refine .next (one ⟨0, by decide⟩) ?_
  refine .next (one ⟨1, by decide⟩) ?_
  refine .next (one ⟨2, by decide⟩) ?_
  refine .next (one ⟨3, by decide⟩) ?_
  refine .next (one ⟨4, by decide⟩) ?_
  refine .next (one ⟨5, by decide⟩) ?_
  refine .next (one ⟨6, by decide⟩) ?_
  refine .next (one ⟨7, by decide⟩) ?_
  refine .next (one ⟨8, by decide⟩) ?_
  refine .next (one ⟨9, by decide⟩) ?_
  refine .next (one ⟨10, by decide⟩) ?_
  refine .next (one ⟨11, by decide⟩) ?_
  exact .zero _

private theorem effect (base : Word) (s : State) (e : EqualEntry base s) :
    (executeDecoded base s).mem = s.mem.write64 (s.readReg64 (.gpr 2)) (referenceValue s) ∧
    (executeDecoded base s).readReg64 (.gpr 0) = 0 ∧
    (executeDecoded base s).pc = s.readReg64 (.gpr 30) ∧
    (executeDecoded base s).sp = s.sp ∧ (executeDecoded base s).status = .Running ∧
    ambient (executeDecoded base s) = ambient s := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ ambient (executePrefix base s 12) = _
  change (executePrefix base s 12).mem = _ ∧
    (executePrefix base s 12).readReg64 (.gpr 0) = _ ∧
    (executePrefix base s 12).pc = _ ∧
    (executePrefix base s 12).sp = _ ∧ (executePrefix base s 12).status = _ ∧ _
  rw [prefix12 base s e]
  simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1,
    regAdvance, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, State.setPC, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, ambient, e.running]
  exact congrArg (s.mem.write64 (s.regs.regs 2#5)) (written_reference s e)

private theorem preserved (base : Word) (s : State) (e : EqualEntry base s)
    (i : BitVec 5) (h0 : i ≠ 0) (h3 : i ≠ 3) (h4 : i ≠ 4) :
    (executeDecoded base s).regs.read i = s.regs.read i := by
  change i ≠ 0#5 at h0
  change i ≠ 3#5 at h3
  change i ≠ 4#5 at h4
  change (executePrefix base s 12).regs.read i = _
  rw [prefix12 base s e]
  simp [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1,
    regAdvance, State.readReg64, State.writeReg64, State.advancePC, State.setMem,
      State.setPState, State.setPC, RegFile.read, RegFile.write, e.pc, BitVec.add_assoc, h0, h3, h4]

private theorem modeledTrace_fixed (base : Word) (s : State) (e : EqualEntry base s) :
    modeledTrace base s = expectedTrace base
      (s.readReg64 (.gpr 0)) (s.readReg64 (.gpr 1)) (s.readReg64 (.gpr 2)) := by
  have h1 := prefixFacts base s e ⟨1, by decide⟩
  have h2 := prefixFacts base s e ⟨2, by decide⟩
  have h3 := prefixFacts base s e ⟨3, by decide⟩
  have h4 := prefixFacts base s e ⟨4, by decide⟩
  have h5 := prefixFacts base s e ⟨5, by decide⟩
  have h6 := prefixFacts base s e ⟨6, by decide⟩
  have h7 := prefixFacts base s e ⟨7, by decide⟩
  have h8 := prefixFacts base s e ⟨8, by decide⟩
  have h9 := prefixFacts base s e ⟨9, by decide⟩
  have h10 := prefixFacts base s e ⟨10, by decide⟩
  have h11 := prefixFacts base s e ⟨11, by decide⟩
  change [observe (executePrefix base s 0) instructions[0]!,
    observe (executePrefix base s 1) instructions[1]!,
    observe (executePrefix base s 2) instructions[2]!,
    observe (executePrefix base s 3) instructions[3]!,
    observe (executePrefix base s 4) instructions[4]!,
    observe (executePrefix base s 5) instructions[5]!,
    observe (executePrefix base s 6) instructions[6]!,
    observe (executePrefix base s 7) instructions[7]!,
    observe (executePrefix base s 8) instructions[8]!,
    observe (executePrefix base s 9) instructions[9]!,
    observe (executePrefix base s 10) instructions[10]!,
    observe (executePrefix base s 11) instructions[11]!] = _
  have zero : executePrefix base s 0 = s := rfl
  have index1 : (executePrefix base s 1).readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) :=
    (h1.2.2.2 (by decide)).2.1
  have input3 : (executePrefix base s 3).readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) :=
    (h3.2.2.2 (by decide)).1
  have input7 : (executePrefix base s 7).readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) :=
    (h7.2.2.2 (by decide)).1
  have output9 : (executePrefix base s 9).readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) :=
    (h9.2.2.2 (by decide)).2.2
  simp [expectedTrace, observe, instructions, zero, e.pc,
    h1.2.2.1, h2.2.2.1, h3.2.2.1, h4.2.2.1, h5.2.2.1, h6.2.2.1, h7.2.2.1, h8.2.2.1, h9.2.2.1, h10.2.2.1, h11.2.2.1,
    index1, input3, input7, output9]
theorem statusGuarantee : StatusGuarantee := by
  intro base s e
  have h := effect base s e
  exact ⟨h.2.1, h.2.2.2.2.1⟩

theorem referenceGuarantee : ReferenceGuarantee := by
  intro base s e
  rw [(effect base s e).1, read64_write64]

theorem priorIndependent : PriorIndependent := by
  intro b c s t hs ht same
  rw [referenceGuarantee b s hs, referenceGuarantee c t ht, same]

theorem exactEffect : ExactEffect := by
  intro base s e
  exact ⟨(effect base s e).1, (effect base s e).2.2.2.2.2⟩

theorem accessAndFrame : AccessAndFrame := by
  intro base s e
  refine ⟨modeledTrace_fixed base s e, ?_⟩
  intro address outside
  rw [(effect base s e).1]
  exact write64_frame s.mem (s.readReg64 (.gpr 2)) address _ outside

theorem callGuarantee : CallGuarantee := by
  intro base s e
  have h := effect base s e
  refine ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_, (effect base s e).2.2.2.2.2⟩
  intro i i0 i3 i4
  exact preserved base s e i i0 i3 i4

theorem fetchedSteps : FetchedSteps := by
  intro base s e
  exact reached base s e

theorem publicTrace : PublicTrace := by
  intro base s t hs ht hp hi ho
  constructor
  · rw [modeledTrace_fixed base s hs, modeledTrace_fixed base t ht, hp, hi, ho]
  · simp [modeledTrace]

theorem traceCoverage : TraceCoverage := by
  intro base s e
  exact ⟨modeledTrace_fixed base s e, by simp [modeledTrace]⟩

theorem equal : EqualExpected := by
  exact ⟨statusGuarantee, statusGuarantee, referenceGuarantee, priorIndependent,
    exactEffect, exactEffect, accessAndFrame, exactEffect, exactEffect, exactEffect,
    exactEffect, exactEffect, exactEffect, exactEffect, callGuarantee,
    accessAndFrame, exactEffect, fetchedSteps, fetchedSteps, publicTrace,
    publicTrace, publicTrace, traceCoverage, referenceGuarantee, traceCoverage,
    exactEffect, exactEffect, exactEffect, exactEffect⟩

end Quic.RecordAt.ARM64
