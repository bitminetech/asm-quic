import Proofs.QuicHistoryReserveARM64Fetch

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
