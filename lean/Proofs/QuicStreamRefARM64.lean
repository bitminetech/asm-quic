import Models.QuicStreamRefARM64
import Reference.QuicStreamRef

namespace Quic.StreamRef.ARM64
open Arm64

private theorem addCarryZero (x y : Word) :
    (AddWithCarry64 x y false).1 = x + y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem write8_perm (m : Memory) (p a : Word) (b : BitVec 8) :
    (m.write8 p b).perm a = m.perm a := by
  by_cases eq : a = p
  · subst a
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases m.cells p with
    | none => rfl
    | some cell =>
      obtain ⟨permission, byte⟩ := cell
      cases permission <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]

private theorem write64_perm (m : Memory) (p a x : Word) :
    (m.write64 p x).perm a = m.perm a := by
  simp only [Memory.write64, write8_perm]

private theorem write64_allPerm (m : Memory) (p a x : Word) (f : Option Perm → Bool) (n : Nat) :
    (m.write64 p x).allPerm f a n = m.allPerm f a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allPerm, write64_perm]
    rw [ih]

private theorem writePerm (m : Memory) (p a x : Word) (n : Nat) :
    (m.write64 p x).canWrite a n = m.canWrite a n :=
  write64_allPerm m p a x _ n

theorem decode_linked : words.map Arm64.decode = body.map some := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 3000000 in
theorem computed (base : Word) (s : State) (a : Access s) :
    let t := executePrefix base s 14
    t.mem = afterCount s ∧ t.pc = reg s 30 ∧ reg t 0 = 0 ∧
    ambient t = ambient s ∧
    (∀ i, i ≠ 0 → i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 8 → reg t i = reg s i) := by
  have r0 : s.mem.canRead (s.regs.regs 3#5 + 48#64) 8 = true := a.readCount
  have r1 : s.mem.canRead (s.regs.regs 0#5) 1 = true := a.readKind
  have r2 : s.mem.canRead (s.regs.regs 1#5) 2 = true := a.readGeneration
  have r3 : s.mem.canRead (s.regs.regs 2#5) 4 = true := a.readSlot
  have w0 : s.mem.canWrite (s.regs.regs 3#5 + 64#64 +
      (s.mem.read64 (s.regs.regs 3#5 + 48#64) <<< 4)) 8 = true := a.writeLo
  have w1 : s.mem.canWrite (s.regs.regs 3#5 + 64#64 +
      (s.mem.read64 (s.regs.regs 3#5 + 48#64) <<< 4) + 8#64) 8 = true := a.writeHi
  have w2 : s.mem.canWrite (s.regs.regs 3#5 + 48#64) 8 = true := a.writeCount
  simp [executePrefix, body, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, Memory.writeSized,
    execAddSubImm, execAddSubShift, evalAddSub, execLogicalShift, evalLogical, shiftVal, shift64, addCarryZero,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
    State.setMem, State.setPC, RegFile.read, RegFile.write, r0, r1, r2, r3, w0, w1, w2, writePerm,
    afterCount, afterHigh, afterLow, packet, kindPtr, generationPtr, slotPtr, used, targetSlot, lo, hi, ambient]
  intro i i0 i4 i5 i6 i7 i8
  simp [i0, i4, i5, i6, i7, i8]

private theorem fetch_instruction {base : Word} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (body[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (body[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_linked
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < body.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

private theorem read8_write8_ne (m : Memory) (p address : Word) (value : BitVec 8)
    (outside : address ≠ p) : (m.write8 p value).read8 address = m.read8 address := by
  simp [Memory.read8, Memory.write8, outside]

theorem read8_frame (m : Memory) (p address value : Word)
    (outside : ∀ i, i < 8 → address ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p value).read8 address = m.read8 address := by
  simp only [Memory.write64, BitVec.add_zero]
  rw [read8_write8_ne _ _ _ _ (by simpa using outside 7 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 6 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 5 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 4 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 3 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 2 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 1 (by decide)),
    read8_write8_ne _ _ _ _ (by simpa using outside 0 (by decide))]

theorem image_frame {base p v : Word} {m : Memory} (image : HasImage base m)
    (apart : ∀ i j, i < 56 → j < 8 →
      base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    HasImage base (m.write64 p v) := by
  intro i
  obtain ⟨aligned, exec, bytes⟩ := image i
  let pc := base + BitVec.ofNat 64 (4 * i.val)
  change pc.toNat % 4 = 0 ∧ (m.write64 p v).canExec pc 4 = true ∧
    (m.write64 p v).read32 pc = words[i.val]
  refine ⟨aligned, (write64_allPerm m p pc v _ 4).trans exec, ?_⟩
  have byte (n : Nat) (hn : n < 4) :
      (m.write64 p v).read8 (pc + BitVec.ofNat 64 n) = m.read8 (pc + BitVec.ofNat 64 n) := by
    apply read8_frame
    intro j hj
    unfold pc
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply apart _ _ _ hj
    have bound : i.val < 14 := i.isLt
    omega
  have b0 : (m.write64 p v).read8 pc = m.read8 pc := by simpa using byte 0 (by decide)
  simp only [Memory.read32, BitVec.add_zero]
  rw [b0, byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]
  simpa only [Memory.read32, pc, BitVec.add_zero] using bytes

structure CodeFrame (base : Word) (s : State) : Prop where
  low : ∀ i j, i < 56 → j < 8 →
    base + BitVec.ofNat 64 i ≠ targetSlot s + BitVec.ofNat 64 j
  high : ∀ i j, i < 56 → j < 8 →
    base + BitVec.ofNat 64 i ≠ targetSlot s + 8 + BitVec.ofNat 64 j
  count : ∀ i j, i < 56 → j < 8 →
    base + BitVec.ofNat 64 i ≠ packet s + 48 + BitVec.ofNat 64 j

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
private theorem ready (base : Word) (s : State) (a : Access s) (image : HasImage base s.mem)
    (frame : CodeFrame base s) (pc : s.pc = base) (alive : s.status = .Running)
    (n : Nat) (bound : n < 14) :
    let t := executePrefix base s n
    t.pc = base + BitVec.ofNat 64 (4 * n) ∧ t.status = .Running ∧ HasImage base t.mem := by
  have r0 : s.mem.canRead (s.regs.regs 3#5 + 48#64) 8 = true := a.readCount
  have r1 : s.mem.canRead (s.regs.regs 0#5) 1 = true := a.readKind
  have r2 : s.mem.canRead (s.regs.regs 1#5) 2 = true := a.readGeneration
  have r3 : s.mem.canRead (s.regs.regs 2#5) 4 = true := a.readSlot
  have w0 : s.mem.canWrite (s.regs.regs 3#5 + 64#64 +
      (s.mem.read64 (s.regs.regs 3#5 + 48#64) <<< 4)) 8 = true := a.writeLo
  have w1 : s.mem.canWrite (s.regs.regs 3#5 + 64#64 +
      (s.mem.read64 (s.regs.regs 3#5 + 48#64) <<< 4) + 8#64) 8 = true := a.writeHi
  have w2 : s.mem.canWrite (s.regs.regs 3#5 + 48#64) 8 = true := a.writeCount
  have low := image_frame image frame.low (v := lo s)
  have high := image_frame low frame.high (v := hi s)
  have full := image_frame high frame.count (v := used s + 1)
  simp [BitVec.add_assoc] at w0 w1
  simp [targetSlot, packet, used, lo, hi, kindPtr, generationPtr, slotPtr, State.readReg64, RegFile.read,
    BitVec.add_assoc] at low high full
  have cases₀ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega
  rcases cases₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [executePrefix, body, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, Memory.writeSized,
      execAddSubImm, execAddSubShift, evalAddSub, execLogicalShift, evalLogical, shiftVal, shift64, addCarryZero,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
      State.setMem, State.setPC, RegFile.read, RegFile.write, r0, r1, r2, r3, w0, w1, w2, writePerm,
      afterCount, afterHigh, afterLow, packet, kindPtr, generationPtr, slotPtr, used, targetSlot, lo, hi, ambient,
      BitVec.add_assoc, alive, pc, image, low, high, full]

private theorem prefix_next (base : Word) (s : State) (i : Fin words.length) :
    (program base).evalInst (body[i.val]'(by exact i.isLt))
      (executePrefix base s i.val) = executePrefix base s (i.val + 1) := by
  have bound : i.val < 14 := i.isLt
  have cases₀ : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 := by omega
  rcases cases₀ with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [executePrefix, body, *]

theorem fetched_retirement (base : Word) (s : State) (a : Access s)
    (image : HasImage base s.mem) (frame : CodeFrame base s)
    (pc : s.pc = base) (alive : s.status = .Running) :
    Retired (program base) 14 s (executePrefix base s 14) := by
  have stepAt (n : Nat) (bound : n < 14) :
      Step (program base) (executePrefix base s n) (executePrefix base s (n + 1)) := by
    obtain ⟨atPC, running, currentImage⟩ := ready base s a image frame pc alive n bound
    let i : Fin words.length := ⟨n, bound⟩
    rw [← prefix_next base s i]
    apply Step.exec running
    rw [atPC]
    exact fetch_instruction currentImage i
  have replay (k : Nat) (hk : k ≤ 14) :
      Retired (program base) k (executePrefix base s (14 - k)) (executePrefix base s 14) := by
    induction k with
    | zero => exact .zero _
    | succ k ih =>
      have next := stepAt (14 - (k + 1)) (by omega)
      have equal : 14 - (k + 1) + 1 = 14 - k := by omega
      rw [equal] at next
      exact .next next (ih (by omega))
  exact replay 14 (by decide)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
theorem fixed_trace (base : Word) (s : State) (a : Access s) (pc : s.pc = base) :
    trace base s = publicTrace base s := by
  have r0 : s.mem.canRead (s.regs.regs 3#5 + 48#64) 8 = true := a.readCount
  have r1 : s.mem.canRead (s.regs.regs 0#5) 1 = true := a.readKind
  have r2 : s.mem.canRead (s.regs.regs 1#5) 2 = true := a.readGeneration
  have r3 : s.mem.canRead (s.regs.regs 2#5) 4 = true := a.readSlot
  have w0 : s.mem.canWrite (s.regs.regs 3#5 + 64#64 +
      (s.mem.read64 (s.regs.regs 3#5 + 48#64) <<< 4)) 8 = true := a.writeLo
  have w1 : s.mem.canWrite (s.regs.regs 3#5 + 64#64 +
      (s.mem.read64 (s.regs.regs 3#5 + 48#64) <<< 4) + 8#64) 8 = true := a.writeHi
  have w2 : s.mem.canWrite (s.regs.regs 3#5 + 48#64) 8 = true := a.writeCount
  simp [BitVec.add_assoc] at w0 w1
  change [observe (executePrefix base s 0) body[0]!,
    observe (executePrefix base s 1) body[1]!,
    observe (executePrefix base s 2) body[2]!,
    observe (executePrefix base s 3) body[3]!,
    observe (executePrefix base s 4) body[4]!,
    observe (executePrefix base s 5) body[5]!,
    observe (executePrefix base s 6) body[6]!,
    observe (executePrefix base s 7) body[7]!,
    observe (executePrefix base s 8) body[8]!,
    observe (executePrefix base s 9) body[9]!,
    observe (executePrefix base s 10) body[10]!,
    observe (executePrefix base s 11) body[11]!,
    observe (executePrefix base s 12) body[12]!,
    observe (executePrefix base s 13) body[13]!] = _
  simp [executePrefix, body, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, Memory.writeSized,
    execAddSubImm, execAddSubShift, evalAddSub, execLogicalShift, evalLogical, shiftVal, shift64, addCarryZero,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
    State.setMem, State.setPC, RegFile.read, RegFile.write, r0, r1, r2, r3, w0, w1, w2, writePerm,
    afterCount, afterHigh, afterLow, packet, kindPtr, generationPtr, slotPtr, used, targetSlot, lo, hi,
    observe, publicTrace, BitVec.add_assoc, pc]


end Quic.StreamRef.ARM64
