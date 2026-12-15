import Proofs.QuicHistoryReserveARM64Scan

namespace Quic.HistoryReserve.ARM64

open Arm64
abbrev Word := BitVec 64

private def copyReadPair : Instr :=
  .ldp .W64 false (.gpr 11) (.gpr 12) (.Offset (.gpr 25) 0)

private def copyReadInfo : Instr :=
  .ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 25) 16)

private def copyWritePair : Instr :=
  .stp .W64 (.gpr 11) (.gpr 12) (.Offset (.gpr 9) 0)

private def copyWriteInfo : Instr :=
  .str .X64 (.gpr 13) (.Offset (.gpr 9) 16)

theorem copy_instructions :
    decode words[76]! = some copyReadPair ∧
    decode words[77]! = some copyReadInfo ∧
    decode words[78]! = some copyWritePair ∧
    decode words[79]! = some copyWriteInfo := by
  decide +kernel

private theorem pairLoad (base : Word) (s : State)
    (first : s.mem.canRead (s.readReg64 (.gpr 25)) 8 = true)
    (second : s.mem.canRead (s.readReg64 (.gpr 25) + 8) 8 = true) :
    (program base).evalInst copyReadPair s =
      ((s.writeReg64 (.gpr 11) (s.mem.read64 (s.readReg64 (.gpr 25)))).writeReg64 (.gpr 12)
        (s.mem.read64 (s.readReg64 (.gpr 25) + 8))).advancePC := by
  change s.mem.canRead (s.regs.read 25#5) 8 = true at first
  change s.mem.canRead (s.regs.read 25#5 + 8#64) 8 = true at second
  simp [copyReadPair, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, MemWidth.bytes, State.readReg64,
    first, second, State.writeReg]

private theorem infoLoad (base : Word) (s : State)
    (readable : s.mem.canRead (s.readReg64 (.gpr 25) + 16) 8 = true) :
    (program base).evalInst copyReadInfo s =
      (s.writeReg64 (.gpr 13) (s.mem.read64 (s.readReg64 (.gpr 25) + 16))).advancePC := by
  change s.mem.canRead (s.regs.read 25#5 + 16#64) 8 = true at readable
  simp [copyReadInfo, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, State.readReg64, State.writeReg, readable]

private theorem pairStore (base : Word) (s : State)
    (first : s.mem.canWrite (s.readReg64 (.gpr 9)) 8 = true)
    (second : s.mem.canWrite (s.readReg64 (.gpr 9) + 8) 8 = true) :
    (program base).evalInst copyWritePair s =
      (s.setMem ((s.mem.write64 (s.readReg64 (.gpr 9)) (s.readReg64 (.gpr 11))).write64
        (s.readReg64 (.gpr 9) + 8) (s.readReg64 (.gpr 12)))).advancePC := by
  change s.mem.canWrite (s.regs.read 9#5) 8 = true at first
  change s.mem.canWrite (s.regs.read 9#5 + 8#64) 8 = true at second
  simp [copyWritePair, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, MemWidth.bytes, State.readReg64,
    first, second]

private theorem infoStore (base : Word) (s : State)
    (writable : s.mem.canWrite (s.readReg64 (.gpr 9) + 16) 8 = true) :
    (program base).evalInst copyWriteInfo s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr 9) + 16)
        (s.readReg64 (.gpr 13)))).advancePC := by
  change s.mem.canWrite (s.regs.read 9#5 + 16#64) 8 = true at writable
  simp [copyWriteInfo, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, State.readReg64, writable]

def copyMemory (mem : Memory) (src dst : Word) : Memory :=
  (((mem.write64 dst (mem.read64 src)).write64 (dst + 8) (mem.read64 (src + 8))).write64
    (dst + 16) (mem.read64 (src + 16)))

private def pairMemory (mem : Memory) (src dst : Word) : Memory :=
  (mem.write64 dst (mem.read64 src)).write64 (dst + 8) (mem.read64 (src + 8))

/-- A compaction iteration loads all three words from the original memory
before writing, including when the source and destination alias. -/
theorem copy_memory (base : Word) (s : State)
    (readFirst : s.mem.canRead (s.readReg64 (.gpr 25)) 8 = true)
    (readSecond : s.mem.canRead (s.readReg64 (.gpr 25) + 8) 8 = true)
    (readInfo : s.mem.canRead (s.readReg64 (.gpr 25) + 16) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 (.gpr 9)) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 (.gpr 9) + 8) 8 = true)
    (writeInfo : (pairMemory s.mem (s.readReg64 (.gpr 25)) (s.readReg64 (.gpr 9))).canWrite
      (s.readReg64 (.gpr 9) + 16) 8 = true) :
    let after := [copyReadPair, copyReadInfo, copyWritePair, copyWriteInfo].foldl
      (fun state instr => (program base).evalInst instr state) s
    after.mem = copyMemory s.mem (s.readReg64 (.gpr 25)) (s.readReg64 (.gpr 9)) := by
  simp only [List.foldl_cons, List.foldl_nil]
  rw [pairLoad base _ readFirst readSecond]
  rw [infoLoad base _ (by
    simpa [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.advancePC] using readInfo)]
  rw [pairStore base _
    (by simpa [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.advancePC] using writeFirst)
    (by simpa [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.advancePC] using writeSecond)]
  rw [infoStore base _ (by
    simpa [pairMemory, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setMem] using writeInfo)]
  simp [copyMemory, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.advancePC,
    State.setMem]

private theorem transferStep (base : Word) (state : State) (i : Fin words.length)
    (image : HasImage base state.mem) (running : state.status = .Running)
    (pc : state.pc = base + BitVec.ofNat 64 (4 * i.val))
    (inst : Instr) (decoded : decode words[i.val] = some inst) :
    Step (program base) state ((program base).evalInst inst state) := by
  apply Step.exec running
  rw [pc, fetch_instruction image i, decoded]

/-- Four consecutive fetched instructions load and write one entry. The
platform's executable mapping retains the same image after writing output RAM. -/
theorem fetched_copy (base : Word) (s : State) (pc : s.pc = base + 304)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (readFirst : s.mem.canRead (s.readReg64 (.gpr 25)) 8 = true)
    (readSecond : s.mem.canRead (s.readReg64 (.gpr 25) + 8) 8 = true)
    (readInfo : s.mem.canRead (s.readReg64 (.gpr 25) + 16) 8 = true)
    (writeFirst : s.mem.canWrite (s.readReg64 (.gpr 9)) 8 = true)
    (writeSecond : s.mem.canWrite (s.readReg64 (.gpr 9) + 8) 8 = true)
    (writeInfo : (pairMemory s.mem (s.readReg64 (.gpr 25)) (s.readReg64 (.gpr 9))).canWrite
      (s.readReg64 (.gpr 9) + 16) 8 = true)
    (stableImage : HasImage base (pairMemory s.mem (s.readReg64 (.gpr 25)) (s.readReg64 (.gpr 9)))) :
    ∃ after, ScanSteps (program base) s after ∧
      after.mem = copyMemory s.mem (s.readReg64 (.gpr 25)) (s.readReg64 (.gpr 9)) ∧
      after.status = .Running ∧ after.pc = base + 320 ∧
      after.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) ∧
      after.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) ∧
      after.readReg64 (.gpr 10) = s.readReg64 (.gpr 10) := by
  let src := s.readReg64 (.gpr 25)
  let dst := s.readReg64 (.gpr 9)
  let pair := ((s.writeReg64 (.gpr 11) (s.mem.read64 src)).writeReg64
    (.gpr 12) (s.mem.read64 (src + 8))).advancePC
  let read := (pair.writeReg64 (.gpr 13) (s.mem.read64 (src + 16))).advancePC
  let wrote := (read.setMem (pairMemory s.mem src dst)).advancePC
  let after := (program base).evalInst copyWriteInfo wrote
  have pairEffect : (program base).evalInst copyReadPair s = pair :=
    pairLoad base s readFirst readSecond
  have readEffect : (program base).evalInst copyReadInfo pair = read := by
    rw [infoLoad base pair (by
      simpa [pair, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using readInfo)]
    simp [read, pair, src, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have writeEffect : (program base).evalInst copyWritePair read = wrote := by
    rw [pairStore base read
      (by simpa [read, pair, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using writeFirst)
      (by simpa [read, pair, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using writeSecond)]
    simp [wrote, read, pair, src, dst, pairMemory, State.readReg64, State.writeReg64,
      State.advancePC, RegFile.read, RegFile.write]
  have pc1 : pair.pc = base + 308 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pc2 : read.pc = base + 312 := by
    change pair.pc + 4 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : wrote.pc = base + 316 := by
    change read.pc + 4 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have p0 := transferStep base s ⟨76, by decide +kernel⟩ image running pc copyReadPair (by decide +kernel)
  have p1 := transferStep base pair ⟨77, by decide +kernel⟩ image running pc1 copyReadInfo (by decide +kernel)
  have p2 := transferStep base read ⟨78, by decide +kernel⟩ image running pc2 copyWritePair (by decide +kernel)
  have p3 := transferStep base wrote ⟨79, by decide +kernel⟩ stableImage running pc3 copyWriteInfo (by decide +kernel)
  rw [pairEffect] at p0
  rw [readEffect] at p1
  rw [writeEffect] at p2
  have effect : after = (wrote.setMem (wrote.mem.write64 (dst + 16)
      (s.mem.read64 (src + 16)))).advancePC := by
    have sameDst : wrote.readReg64 (.gpr 9) = dst := by
      simp [wrote, read, pair, dst, State.setMem, State.readReg64, State.writeReg64, State.advancePC,
        RegFile.read, RegFile.write]
    have sameInfo : wrote.readReg64 (.gpr 13) = s.mem.read64 (src + 16) := by
      simp [wrote, read, State.setMem, State.readReg64, State.writeReg64, State.advancePC,
        RegFile.read, RegFile.write]
    have permission : wrote.mem.canWrite (wrote.readReg64 (.gpr 9) + 16) 8 = true := by
      rw [sameDst]
      exact writeInfo
    change (program base).evalInst copyWriteInfo wrote = _
    rw [infoStore base wrote permission, sameDst, sameInfo]
  refine ⟨after, .next p0 (.next p1 (.next p2 (.next p3 (.done _)))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have bytes := copy_memory base s readFirst readSecond readInfo writeFirst writeSecond writeInfo
    simp only [List.foldl_cons, List.foldl_nil, pairEffect, readEffect, writeEffect] at bytes
    exact bytes
  · rw [effect]
    exact running
  · rw [effect]
    change wrote.pc + 4 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  · rw [effect]
    simp [wrote, read, pair, State.setMem, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write]
  · rw [effect]
    simp [wrote, read, pair, State.setMem, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write]
  · rw [effect]
    simp [wrote, read, pair, State.setMem, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write]

/-- A zero count exits compaction before any source access. A positive count
enters the fetched copy with its registers and memory intact. -/
theorem fetched_copy_guard (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 300) :
    Step (program base) s
      (s.setPC (if s.readReg64 (.gpr 10) = 0 then base + 336 else base + 304)) := by
  let guard : Instr := .cbz .W64 false (.gpr 10) 36
  have edge := transferStep base s ⟨75, by decide +kernel⟩ image running pc guard (by decide +kernel)
  have effect : (program base).evalInst guard s =
      s.setPC (if s.readReg64 (.gpr 10) = 0 then base + 336 else base + 304) := by
    change (if s.readReg64 (.gpr 10) == 0 then s.setPC (s.pc + 36) else s.advancePC) = _
    by_cases empty : s.readReg64 (.gpr 10) = 0
    · simp only [empty, beq_self_eq_true, if_true, pc, BitVec.add_assoc]
      rfl
    · simp only [beq_iff_eq, empty, if_false]
      change s.setPC (s.pc + 4) = _
      rw [pc, BitVec.add_assoc]
      rfl
  rwa [effect] at edge

/-- The fetched backedge advances both cursors by one record and reduces the
remaining count. It leaves memory unchanged. -/
theorem fetched_copy_advance (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 320) :
    ∃ out, ScanSteps (program base) s out ∧ out.mem = s.mem ∧
      out.status = .Running ∧ out.pc = base + 300 ∧
      out.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) + 24 ∧
      out.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) + 24 ∧
      out.readReg64 (.gpr 10) = s.readReg64 (.gpr 10) - 1 := by
  let src := (s.writeReg64 (.gpr 25) (s.readReg64 (.gpr 25) + 24)).advancePC
  let dst := (src.writeReg64 (.gpr 9) (s.readReg64 (.gpr 9) + 24)).advancePC
  let count := (dst.writeReg64 (.gpr 10) (s.readReg64 (.gpr 10) - 1)).advancePC
  let addSrc : Instr := .addSubImm .W64 .ADD (.gpr 25) (.gpr 25) 24 false
  let addDst : Instr := .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 24 false
  let subCount : Instr := .addSubImm .W64 .SUB (.gpr 10) (.gpr 10) 1 false
  have pcSrc : src.pc = base + 324 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pcDst : dst.pc = base + 328 := by
    change src.pc + 4 = _
    rw [pcSrc, BitVec.add_assoc]
    rfl
  have pcCount : count.pc = base + 332 := by
    change dst.pc + 4 = _
    rw [pcDst, BitVec.add_assoc]
    rfl
  have a := transferStep base s ⟨80, by decide +kernel⟩ image running pc addSrc (by decide +kernel)
  have b := transferStep base src ⟨81, by decide +kernel⟩ image running pcSrc addDst (by decide +kernel)
  have c := transferStep base dst ⟨82, by decide +kernel⟩ image running pcDst subCount (by decide +kernel)
  have d := transferStep base count ⟨83, by decide +kernel⟩ image running pcCount (.b (-32)) (by decide +kernel)
  have aEffect : (program base).evalInst addSrc s = src := by
    simp [addSrc, src, Program.evalInst, execInstWithSvc, evalAddSub, State.readReg,
      State.writeReg, addCarry]
  have bEffect : (program base).evalInst addDst src = dst := by
    simp [addDst, src, dst, Program.evalInst, execInstWithSvc, evalAddSub, State.readReg,
      State.writeReg, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, addCarry]
  have cEffect : (program base).evalInst subCount dst = count := by
    change (dst.writeReg64 (.gpr 10)
      (AddWithCarry64 (dst.readReg64 (.gpr 10)) (~~~(1#64)) true).1).advancePC = _
    rw [subtractOne]
    simp [src, dst, count, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write]
  rw [aEffect] at a
  rw [bEffect] at b
  rw [cEffect] at c
  change Step (program base) count (count.setPC (count.pc + (-32))) at d
  rw [pcCount, BitVec.add_assoc] at d
  refine ⟨count.setPC (base + 300), .next a (.next b (.next c (.next d (.done _)))),
    rfl, running, rfl, ?_, ?_, ?_⟩ <;>
    simp [count, dst, src, State.setPC, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write]

private theorem write64_frame (m : Memory) (p a x : Word)
    (outside : ∀ i < 8, a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p x).cells a = m.cells a := by
  have h0 : a ≠ p := by simpa using outside 0 (by decide)
  have h1 := outside 1 (by decide)
  have h2 := outside 2 (by decide)
  have h3 := outside 3 (by decide)
  have h4 := outside 4 (by decide)
  have h5 := outside 5 (by decide)
  have h6 := outside 6 (by decide)
  have h7 := outside 7 (by decide)
  simp [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem pair_frame (m : Memory) (src dst addr : Word)
    (outside : ∀ i < 16, addr ≠ dst + BitVec.ofNat 64 i) :
    (pairMemory m src dst).cells addr = m.cells addr := by
  have right : ∀ i < 8, addr ≠ dst + 8 + BitVec.ofNat 64 i := by
    intro i hi
    change addr ≠ dst + BitVec.ofNat 64 8 + BitVec.ofNat 64 i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside (8 + i) (by omega)
  exact (write64_frame _ _ _ _ right).trans
    (write64_frame _ _ _ _ (fun i hi => outside i (by omega)))

private theorem image_frame (base : Word) (m after : Memory) (image : HasImage base m)
    (frame : ∀ j < 4 * words.length,
      after.cells (base + BitVec.ofNat 64 j) = m.cells (base + BitVec.ofNat 64 j)) :
    HasImage base after := by
  intro i
  obtain ⟨aligned, executable, encoded⟩ := image i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have cell (j : Nat) (inside : j < 4) :
      after.cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame _ (by have bound := i.isLt; omega)
  have p0 : after.cells address = m.cells address := by
    simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ after.canExec address 4 = true ∧
    after.read32 address = words[i.val]
  have exec : after.canExec address 4 = m.canExec address 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have same : after.read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨aligned, exec.trans executable, same.trans encoded⟩

theorem pair_preserves_image (base : Word) (m : Memory) (src dst : Word)
    (image : HasImage base m)
    (disjoint : ∀ i < 16, ∀ j < 4 * words.length,
      dst + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    HasImage base (pairMemory m src dst) := by
  apply image_frame base m _ image
  intro j hj
  apply pair_frame
  intro i hi
  exact (disjoint i hi j hj).symm

/-- The three checked stores leave every cell outside the destination entry
unchanged, including unread source records during in-place compaction. -/
theorem copy_frame (m : Memory) (src dst addr : Word)
    (outside : ∀ i < 24, addr ≠ dst + BitVec.ofNat 64 i) :
    (copyMemory m src dst).cells addr = m.cells addr := by
  have outsidePart (k : Nat) (fit : k + 8 ≤ 24) :
      ∀ i < 8, addr ≠ dst + BitVec.ofNat 64 k + BitVec.ofNat 64 i := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside (k + i) (by omega)
  unfold copyMemory
  exact (write64_frame _ _ _ _ (outsidePart 16 (by decide))).trans
    ((write64_frame _ _ _ _ (outsidePart 8 (by decide))).trans
    (write64_frame _ _ _ _ (fun i hi => outside i (by omega))))

theorem copy_preserves_image (base : Word) (m : Memory) (src dst : Word)
    (image : HasImage base m)
    (disjoint : ∀ i < 24, ∀ j < 4 * words.length,
      dst + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    HasImage base (copyMemory m src dst) := by
  apply image_frame base m _ image
  intro j hj
  apply copy_frame
  intro i hi
  exact (disjoint i hi j hj).symm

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

private theorem write8_lazy (m : Memory) (p a : Word) (x : BitVec 8) :
    m.isLazyFree a = false → (m.write8 p x).isLazyFree a = false := by
  intro h
  by_cases eq : a = p
  · subst a
    simp only [Memory.isLazyFree, Memory.write8, if_true]
    cases m.rawPerm p <;> rfl
  · simpa only [Memory.isLazyFree, Memory.write8, eq, if_false] using h

private theorem write64_lazy (m : Memory) (p a x : Word) :
    m.isLazyFree a = false → (m.write64 p x).isLazyFree a = false := by
  intro h
  unfold Memory.write64
  repeat' apply write8_lazy
  exact h

private theorem write64_noLazy (m : Memory) (p a x : Word) (n : Nat) :
    m.allNoLazyFree a n = true → (m.write64 p x).allNoLazyFree a n = true := by
  induction n generalizing a with
  | zero => simp [Memory.allNoLazyFree]
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true]
    exact fun h => ⟨by have lazy := write64_lazy m p a x (by simpa using h.1); simp [lazy], ih _ h.2⟩

private theorem write64_canRead (m : Memory) (p a x : Word) (n : Nat) :
    m.canRead a n = true → (m.write64 p x).canRead a n = true := by
  simp only [Memory.canRead, write64_allPerm, Bool.and_eq_true]
  exact fun h => ⟨h.1, write64_noLazy m p a x n h.2⟩

/-- Each iteration has readable source words, writable destination words,
and preserves the executable image across its two store instructions. -/
def CopyRegion (base : Word) : Nat → Memory → Word → Word → Prop
  | 0, memory, _, _ => HasImage base memory
  | n + 1, memory, src, dst =>
      HasImage base memory ∧
      memory.canRead src 8 = true ∧ memory.canRead (src + 8) 8 = true ∧
      memory.canRead (src + 16) 8 = true ∧ memory.canWrite dst 8 = true ∧
      memory.canWrite (dst + 8) 8 = true ∧
      (pairMemory memory src dst).canWrite (dst + 16) 8 = true ∧
      HasImage base (pairMemory memory src dst) ∧
      CopyRegion base n (copyMemory memory src dst) (src + 24) (dst + 24)

/-- Initial word permissions and destination separation from the image
suffice for every iteration, even when source and destination overlap. -/
def CopyFootprint (base : Word) (memory : Memory) : Nat → Word → Word → Prop
  | 0, _, _ => True
  | n + 1, src, dst =>
      memory.canRead src 8 = true ∧ memory.canRead (src + 8) 8 = true ∧
      memory.canRead (src + 16) 8 = true ∧ memory.canWrite dst 8 = true ∧
      memory.canWrite (dst + 8) 8 = true ∧ memory.canWrite (dst + 16) 8 = true ∧
      (∀ i < 24, ∀ j < 4 * words.length,
        dst + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) ∧
      CopyFootprint base memory n (src + 24) (dst + 24)

private theorem footprint_lift (base : Word) (m after : Memory)
    (r : ∀ a, m.canRead a 8 = true → after.canRead a 8 = true)
    (w : ∀ a, after.canWrite a 8 = m.canWrite a 8)
    (n : Nat) (src dst : Word) :
    CopyFootprint base m n src dst → CopyFootprint base after n src dst := by
  induction n generalizing src dst with
  | zero => exact fun already => already
  | succ n ih =>
    intro footprint
    obtain ⟨r0, r8, r16, w0, w8, w16, apart, rest⟩ := footprint
    exact ⟨r _ r0, r _ r8, r _ r16, (w _).trans w0, (w _).trans w8,
      (w _).trans w16, apart, ih _ _ rest⟩

theorem region_from_footprint (base : Word) (n : Nat) (m : Memory) (src dst : Word)
    (image : HasImage base m) (footprint : CopyFootprint base m n src dst) :
    CopyRegion base n m src dst := by
  induction n generalizing m src dst with
  | zero => exact image
  | succ n ih =>
    obtain ⟨r0, r8, r16, w0, w8, w16, disjoint, remaining⟩ := footprint
    have pairW : ∀ a, (pairMemory m src dst).canWrite a 8 = m.canWrite a 8 := by
      intro a
      simp only [pairMemory, Memory.canWrite, write64_allPerm]
    have copyR : ∀ a, m.canRead a 8 = true → (copyMemory m src dst).canRead a 8 = true := by
      intro a readable
      unfold copyMemory
      exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ readable))
    have copyW : ∀ a, (copyMemory m src dst).canWrite a 8 = m.canWrite a 8 := by
      intro a
      simp only [copyMemory, Memory.canWrite, write64_allPerm]
    have rest := footprint_lift base m _ copyR copyW n (src + 24) (dst + 24) remaining
    exact ⟨image, r0, r8, r16, w0, w8, (pairW (dst + 16)).trans w16,
      pair_preserves_image base m src dst image (fun i hi => disjoint i (by omega)),
      ih _ _ _ (copy_preserves_image base m src dst image disjoint) rest⟩

def copyRecords : Nat → Memory → Word → Word → Memory
  | 0, memory, _, _ => memory
  | n + 1, memory, src, dst =>
      copyRecords n (copyMemory memory src dst) (src + 24) (dst + 24)

private theorem steps_append {p : Program} {s t u : State}
    (first : ScanSteps p s t) (second : ScanSteps p t u) : ScanSteps p s u := by
  induction first with
  | done => exact second
  | next edge _ ih => exact .next edge (ih second)

/-- Under the region permissions, the linked compaction loop copies the
requested number of entries through the exit edge. -/
theorem fetched_compaction (base : Word) (n : Nat) (s : State)
    (running : s.status = .Running) (pc : s.pc = base + 300)
    (count : s.readReg64 (.gpr 10) = BitVec.ofNat 64 n) (bound : n < 2^64)
    (region : CopyRegion base n s.mem (s.readReg64 (.gpr 25)) (s.readReg64 (.gpr 9))) :
    ∃ out, ScanSteps (program base) s out ∧ out.pc = base + 336 ∧
      out.mem = copyRecords n s.mem (s.readReg64 (.gpr 25)) (s.readReg64 (.gpr 9)) ∧
      out.readReg64 (.gpr 10) = 0 := by
  induction n generalizing s with
  | zero =>
    have zero : s.readReg64 (.gpr 10) = 0 := count
    have guard := fetched_copy_guard base s region running pc
    rw [if_pos zero] at guard
    exact ⟨s.setPC (base + 336), .next guard (.done _), rfl, rfl, zero⟩
  | succ n ih =>
    obtain ⟨image, read0, read8, read16, write0, write8, write16, pairImage, rest⟩ := region
    have nonzero : s.readReg64 (.gpr 10) ≠ 0 := by
      intro zero
      have value := congrArg BitVec.toNat (count.symm.trans zero)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at value
      change n + 1 = 0 at value
      omega
    let head := s.setPC (base + 304)
    have guard := fetched_copy_guard base s image running pc
    rw [if_neg nonzero] at guard
    obtain ⟨copied, body, bodyMem, bodyRun, bodyPC, bodySrc, bodyDst, bodyCount⟩ :=
      fetched_copy base head rfl image running read0 read8 read16 write0 write8 write16 pairImage
    have remImage : HasImage base copied.mem := by
      rw [bodyMem]
      change HasImage base (copyMemory s.mem (s.readReg64 (.gpr 25)) (s.readReg64 (.gpr 9)))
      cases n with
      | zero => exact rest
      | succ _ => exact rest.1
    obtain ⟨advanced, back, backMem, backRun, backPC, backSrc, backDst, backCount⟩ :=
      fetched_copy_advance base copied remImage bodyRun bodyPC
    change copied.readReg64 (.gpr 25) = s.readReg64 (.gpr 25) at bodySrc
    change copied.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) at bodyDst
    change copied.readReg64 (.gpr 10) = s.readReg64 (.gpr 10) at bodyCount
    change copied.mem = copyMemory s.mem (s.readReg64 (.gpr 25)) (s.readReg64 (.gpr 9)) at bodyMem
    rw [bodySrc] at backSrc
    rw [bodyDst] at backDst
    rw [bodyMem] at backMem
    have nextCount : advanced.readReg64 (.gpr 10) = BitVec.ofNat 64 n := by
      rw [backCount, bodyCount, count, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have nextRegion : CopyRegion base n advanced.mem
        (advanced.readReg64 (.gpr 25)) (advanced.readReg64 (.gpr 9)) := by
      simpa only [backMem, backSrc, backDst] using rest
    obtain ⟨out, tail, exit, memory, exhausted⟩ :=
      ih advanced backRun backPC nextCount (by omega) nextRegion
    rw [backMem, backSrc, backDst] at memory
    exact ⟨out, .next guard (steps_append body (steps_append back tail)), exit, memory, exhausted⟩

/-- The two fetched publish instructions set offset, capacity and count in
the descriptor after compaction has completed. They touch those 24 bytes only. -/
theorem fetched_publish (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 336)
    (first : s.mem.canWrite (s.readReg64 (.gpr 21)) 8 = true)
    (second : s.mem.canWrite (s.readReg64 (.gpr 21) + 8) 8 = true)
    (third : s.mem.canWrite (s.readReg64 (.gpr 21) + 16) 8 = true)
    (disjoint : ∀ i < 24, ∀ j < 4 * words.length,
      s.readReg64 (.gpr 21) + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    let p := s.readReg64 (.gpr 21)
    let published := ((s.mem.write64 p (s.readReg64 (.gpr 26))).write64
      (p + 8) (s.readReg64 (.gpr 23))).write64 (p + 16) (s.readReg64 (.gpr 24))
    ∃ out, ScanSteps (program base) s out ∧ out.status = .Running ∧ out.pc = base + 344 ∧
      out.mem = published ∧ HasImage base out.mem ∧
      (∀ addr, (∀ i < 24, addr ≠ p + BitVec.ofNat 64 i) → out.mem.cells addr = s.mem.cells addr) := by
  dsimp only
  let p := s.readReg64 (.gpr 21)
  let mem := (s.mem.write64 p (s.readReg64 (.gpr 26))).write64 (p + 8) (s.readReg64 (.gpr 23))
  let published := mem.write64 (p + 16) (s.readReg64 (.gpr 24))
  let middle := (s.setMem mem).advancePC
  let out := (middle.setMem published).advancePC
  let pair : Instr := .stp .W64 (.gpr 26) (.gpr 23) (.Offset (.gpr 21) 0)
  let count : Instr := .str .X64 (.gpr 24) (.Offset (.gpr 21) 16)
  have middlePC : middle.pc = base + 340 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have outPC : out.pc = base + 344 := by
    change middle.pc + 4 = _
    rw [middlePC, BitVec.add_assoc]
    rfl
  have outsidePart (addr : Word) (outside : ∀ i < 24, addr ≠ p + BitVec.ofNat 64 i)
      (k : Nat) (fit : k + 8 ≤ 24) :
      ∀ i < 8, addr ≠ p + BitVec.ofNat 64 k + BitVec.ofNat 64 i := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside (k + i) (by omega)
  have middleFrame (addr : Word) (outside : ∀ i < 24, addr ≠ p + BitVec.ofNat 64 i) :
      mem.cells addr = s.mem.cells addr :=
    (write64_frame _ _ _ _ (outsidePart addr outside 8 (by decide))).trans
      (write64_frame _ _ _ _ (fun i hi => outside i (by omega)))
  have outFrame (addr : Word) (outside : ∀ i < 24, addr ≠ p + BitVec.ofNat 64 i) :
      published.cells addr = s.mem.cells addr :=
    (write64_frame _ _ _ _ (outsidePart addr outside 16 (by decide))).trans (middleFrame addr outside)
  have midImage : HasImage base middle.mem :=
    image_frame _ _ _ image (fun j hj => middleFrame _ fun i hi => (disjoint i hi j hj).symm)
  have outImage : HasImage base out.mem :=
    image_frame _ _ _ image (fun j hj => outFrame _ fun i hi => (disjoint i hi j hj).symm)
  have pairEffect : (program base).evalInst pair s = middle := by
    change s.mem.canWrite (s.regs.read 21#5) 8 = true at first
    change s.mem.canWrite (s.regs.read 21#5 + 8#64) 8 = true at second
    simp [pair, middle, mem, p, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, MemWidth.bytes, State.readReg64,
      first, second]
  have countEffect : (program base).evalInst count middle = out := by
    have permit : mem.canWrite (s.regs.read 21#5 + 16#64) 8 = true := by
      change mem.canWrite (s.readReg64 (.gpr 21) + 16) 8 = true
      simpa only [mem, Memory.canWrite, write64_allPerm] using third
    simp [count, out, published, middle, p, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, State.readReg64,
      State.setMem, State.advancePC, permit]
  have a := transferStep base s ⟨84, by decide +kernel⟩ image running pc pair (by decide +kernel)
  have b := transferStep base middle ⟨85, by decide +kernel⟩ midImage running middlePC count (by decide +kernel)
  rw [pairEffect] at a
  rw [countEffect] at b
  exact ⟨out, .next a (.next b (.done _)), running, outPC, rfl, outImage, outFrame⟩

end Quic.HistoryReserve.ARM64
