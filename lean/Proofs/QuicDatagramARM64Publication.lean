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
  have s0 := fetched_step words base s ⟨0, by decide⟩
    (by simpa using pc) image run pairStore (by decide +kernel)
  have s1 := fetched_step words base pair ⟨1, by decide⟩
    pairPC pairImage run infoStore (by decide +kernel)
  have s2 := fetched_step words base info ⟨2, by decide⟩
    infoPC entryImage run countAdd (by decide +kernel)
  have s3 := fetched_step words base added ⟨3, by decide⟩
    addedPC entryImage run countStore (by decide +kernel)
  change Step (program base) s ((program base).evalInst pairStore s) at s0
  change Step (program base) pair ((program base).evalInst infoStore pair) at s1
  change Step (program base) info ((program base).evalInst countAdd info) at s2
  change Step (program base) added ((program base).evalInst countStore added) at s3
  rw [pairEffect] at s0
  rw [infoEffect] at s1
  rw [addEffect] at s2
  rw [countEffect] at s3
  exact ⟨pair, info, added, done, s0, s1, s2, s3, rfl, rfl, rfl, rfl, donePC, run⟩

theorem classify_steps (base : Word) (s : State) (pc : s.pc = base)
    (run : s.status = .Running) (readable : s.mem.canRead (reg s 26 + 40) 8 = true)
    (image : Image classificationWords base s.mem) :
    Classifies (Program.ofWords base classificationWords) base s
      (s.mem.read64 (reg s 26 + 40)) := by
  let p := Program.ofWords base classificationWords
  let flags := s.mem.read64 (reg s 26 + 40)
  let loaded := (s.writeReg64 (.gpr 15) flags).advancePC
  let masked := (loaded.writeReg64 (.gpr 15) (flags &&& 2)).advancePC
  let inverted := (masked.writeReg64 (.gpr 15) ((flags &&& 2) ^^^ 2)).advancePC
  let ready := (inverted.writeReg64 (.gpr 14)
    (reg s 14 ||| (((flags &&& 2) ^^^ 2) <<< 2))).advancePC
  have loadEffect : p.evalInst flagsLoad s = loaded := by
    change s.mem.canRead (s.regs.read 26#5 + 40#64) 8 = true at readable
    simp [flagsLoad, Program.evalInst, execInstWithSvc, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Memory.readSized,
      MemWidth.bytes, State.readReg64, State.writeReg, flags, loaded, reg, readable]
  have maskEffect : p.evalInst elicitMask loaded = masked := by
    simp [elicitMask, Program.evalInst, execInstWithSvc, evalLogical, loaded, masked, State.advancePC,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64, RegFile.read,
      RegFile.write]
  have invertEffect : p.evalInst elicitInvert masked = inverted := by
    simp [elicitInvert, Program.evalInst, execInstWithSvc, evalLogical, loaded, masked, inverted,
      State.advancePC, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      RegFile.read, RegFile.write]
  have combineEffect : p.evalInst infoCombine inverted = ready := by
    simp [infoCombine, Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64, loaded, masked, inverted,
      ready, reg, State.advancePC, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, RegFile.read, RegFile.write]
  have s0 := fetched_step classificationWords base s ⟨0, by decide⟩
    (by simpa using pc) image run flagsLoad (by decide +kernel)
  have s1 := fetched_step classificationWords base loaded ⟨1, by decide⟩
    (by change s.pc + 4 = _; rw [pc]; rfl) image run elicitMask (by decide +kernel)
  have s2 := fetched_step classificationWords base masked ⟨2, by decide⟩
    (by change s.pc + 4 + 4 = _; rw [pc, BitVec.add_assoc]; rfl)
    image run elicitInvert (by decide +kernel)
  have s3 := fetched_step classificationWords base inverted ⟨3, by decide⟩
    (by change s.pc + 4 + 4 + 4 = _; rw [pc]; simp only [BitVec.add_assoc]; rfl)
    image run infoCombine (by decide +kernel)
  change Step p s (p.evalInst flagsLoad s) at s0
  change Step p loaded (p.evalInst elicitMask loaded) at s1
  change Step p masked (p.evalInst elicitInvert masked) at s2
  change Step p inverted (p.evalInst infoCombine inverted) at s3
  rw [loadEffect] at s0
  rw [maskEffect] at s1
  rw [invertEffect] at s2
  rw [combineEffect] at s3
  refine ⟨loaded, masked, inverted, ready, s0, s1, s2, s3, ?_, rfl, ?_, run⟩
  · have encode (space flags : BitVec 64) :
        space ||| (((flags &&& 2) ^^^ 2) <<< (2 : Nat)) = historyInfo space flags := by
      have maskedBit : flags &&& 2#64 = if flags.getLsbD 1 then 2#64 else 0#64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have bit : (2#64).getLsbD i = (i == 1) := by
          rw [BitVec.getLsbD_ofNat]
          change (decide (i < 64) && (2 ^ 1).testBit i) = (i == 1)
          rw [Nat.testBit_two_pow]
          by_cases h : i = 1
          · subst i
            decide +kernel
          · simp [h, Ne.symm h]
        simp only [BitVec.getLsbD_and, bit]
        by_cases atBit : i = 1
        · subst i
          cases flags.getLsbD 1 <;> simp
        · cases flags.getLsbD 1 <;> simp [bit, atBit]
      unfold historyInfo
      change space ||| (((flags &&& 2#64) ^^^ 2#64) <<< (2 : Nat)) =
        space ||| (if flags &&& 2#64 = 0#64 then 8#64 else 0#64)
      rw [maskedBit]
      cases flags.getLsbD 1 <;> simp
    simpa [ready, reg, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write] using encode (reg s 14) flags
  · change s.pc + 4 + 4 + 4 + 4 = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl

#print axioms classify_steps

#print axioms publish_steps

end Quic.Datagram.ARM64
