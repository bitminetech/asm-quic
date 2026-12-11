import Models.QuicDatagramARM64Publication

namespace Quic.Datagram.ARM64

open Arm64

/-- Execute the publication cutpoint with writable RAM and a stable mapping
of the instructions. Packet construction and protection precede this block. -/
theorem publish_steps (base : Word) (s : State) (pc : s.pc = base)
    (run : s.status = .Running) (writable : Writable s) (image : HasImage base s.mem)
    (pairImage : HasImage base (pairMemory s)) (entryImage : HasImage base (entryMemory s)) :
    Publishes (program base) base s := by
  let pair := (s.setMem (pairMemory s)).advancePC
  let info := (pair.setMem (entryMemory s)).advancePC
  let added := (info.writeReg64 (.gpr 11) (reg s 11 + 1)).advancePC
  let done := (added.setMem (publishedMemory s)).advancePC
  have first := writable.first
  have second := writable.second
  have infoWrite := writable.info
  have countWrite := writable.count
  have pairEffect : (program base).evalInst pairStore s = pair := by
    change s.mem.canWrite (s.regs.read 10#5) 8 = true at first
    change s.mem.canWrite (s.regs.read 10#5 + 8#64) 8 = true at second
    simp [pair, pairMemory, reg, pairStore, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, MemWidth.bytes,
      State.readReg64, first, second]
  have infoEffect : (program base).evalInst infoStore pair = info := by
    change (pairMemory s).canWrite (s.regs.read 10#5 + 16#64) 8 = true at infoWrite
    simp [info, pair, entryMemory, reg, infoStore, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, MemWidth.bytes,
      State.readReg64, State.advancePC, State.setMem, infoWrite]
  have addEffect : (program base).evalInst countAdd info = added := by
    simp [countAdd, Program.evalInst, execInstWithSvc, evalAddSub, info, pair, added, reg,
      State.advancePC, State.setMem, State.readReg, State.readReg64, State.writeReg,
      AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  have countEffect : (program base).evalInst countStore added = done := by
    change (entryMemory s).canWrite (s.regs.regs 9#5 + 16#64) 8 = true at countWrite
    simp [done, added, info, pair, publishedMemory, reg, countStore, Program.evalInst,
      execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      Memory.writeSized, MemWidth.bytes, State.readReg64, State.advancePC, State.setMem,
      State.writeReg64, RegFile.read, RegFile.write, countWrite]
  have pairPC : pair.pc = base + 4 := by change s.pc + 4 = _; rw [pc]
  have infoPC : info.pc = base + 8 := by
    change pair.pc + 4 = _
    rw [pairPC, BitVec.add_assoc]
    rfl
  have addedPC : added.pc = base + 12 := by
    change info.pc + 4 = _
    rw [infoPC, BitVec.add_assoc]
    rfl
  have donePC : done.pc = base + 16 := by
    change added.pc + 4 = _
    rw [addedPC, BitVec.add_assoc]
    rfl
  have s0 := fetched_step base s ⟨0, by decide⟩
    (by simpa using pc) image run pairStore (by decide +kernel)
  have s1 := fetched_step base pair ⟨1, by decide⟩
    pairPC pairImage run infoStore (by decide +kernel)
  have s2 := fetched_step base info ⟨2, by decide⟩
    infoPC entryImage run countAdd (by decide +kernel)
  have s3 := fetched_step base added ⟨3, by decide⟩
    addedPC entryImage run countStore (by decide +kernel)
  rw [pairEffect] at s0
  rw [infoEffect] at s1
  rw [addEffect] at s2
  rw [countEffect] at s3
  exact ⟨pair, info, added, done, s0, s1, s2, s3, rfl, rfl, rfl, rfl, donePC, run⟩

#print axioms publish_steps

end Quic.Datagram.ARM64
