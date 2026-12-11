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
    decode words[75]! = some copyReadPair ∧
    decode words[76]! = some copyReadInfo ∧
    decode words[77]! = some copyWritePair ∧
    decode words[78]! = some copyWriteInfo := by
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
theorem fetched_copy (base : Word) (s : State) (pc : s.pc = base + 300)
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
      after.mem = copyMemory s.mem (s.readReg64 (.gpr 25)) (s.readReg64 (.gpr 9)) := by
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
  have pc1 : pair.pc = base + 304 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have pc2 : read.pc = base + 308 := by
    change pair.pc + 4 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : wrote.pc = base + 312 := by
    change read.pc + 4 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have p0 := transferStep base s ⟨75, by decide +kernel⟩ image running pc copyReadPair (by decide +kernel)
  have p1 := transferStep base pair ⟨76, by decide +kernel⟩ image running pc1 copyReadInfo (by decide +kernel)
  have p2 := transferStep base read ⟨77, by decide +kernel⟩ image running pc2 copyWritePair (by decide +kernel)
  have p3 := transferStep base wrote ⟨78, by decide +kernel⟩ stableImage running pc3 copyWriteInfo (by decide +kernel)
  rw [pairEffect] at p0
  rw [readEffect] at p1
  rw [writeEffect] at p2
  refine ⟨after, .next p0 (.next p1 (.next p2 (.next p3 (.done _)))), ?_⟩
  have bytes := copy_memory base s readFirst readSecond readInfo writeFirst writeSecond writeInfo
  simp only [List.foldl_cons, List.foldl_nil, pairEffect, readEffect, writeEffect] at bytes
  exact bytes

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

theorem pair_preserves_image (base : Word) (m : Memory) (src dst : Word)
    (image : HasImage base m)
    (disjoint : ∀ i < 16, ∀ j < 4 * words.length,
      dst + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    HasImage base (pairMemory m src dst) := by
  intro i
  obtain ⟨aligned, executable, encoded⟩ := image i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have cell (j : Nat) (inside : j < 4) :
      (pairMemory m src dst).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    apply pair_frame
    intro offset within
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (disjoint offset within _ (by have bound := i.isLt; omega)).symm
  have p0 : (pairMemory m src dst).cells address = m.cells address := by
    simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (pairMemory m src dst).canExec address 4 = true ∧
    (pairMemory m src dst).read32 address = words[i.val]
  have exec : (pairMemory m src dst).canExec address 4 = m.canExec address 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have same : (pairMemory m src dst).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨aligned, exec.trans executable, same.trans encoded⟩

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

end Quic.HistoryReserve.ARM64
