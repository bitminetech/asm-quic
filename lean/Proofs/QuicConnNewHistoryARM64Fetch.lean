import Expected.QuicConnNewHistoryARM64Fetch
import Proofs.QuicConnNewHistoryARM64

namespace Quic.ConnNew.ARM64

open Arm64

set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem fetchSite {entry : Address} {memory : Memory} (i : Fin descriptorWords.length)
    (aligned : (siteAddress entry i.val).toNat % 4 = 0)
    (executable : memory.canExec (siteAddress entry i.val) 4 = true)
    (word : memory.read32 (siteAddress entry i.val) = descriptorWords[i.val]) :
    (descriptorProgram entry).fetchMem memory (siteAddress entry i.val) =
      some (descriptorInstructions[i.val]'(by exact i.isLt)) := by
  have decoded := congrArg (fun list : List (Option Instr) => list[i.val]?) descriptor_decode
  dsimp only [DecodeExpected] at decoded
  simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (show i.val < descriptorInstructions.length from i.isLt),
    Option.map_some, Option.some.injEq] at decoded
  unfold descriptorProgram Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decoded]
  rfl

theorem descriptor_fetched : FetchedExpected := by
  intro entry s pc running code read pairWrite lastWrite
  let offset := s.mem.read64 (memoryInput s)
  let base := s.readReg64 (.gpr 27) + offset
  let address := descriptorAddress s
  let loaded := (s.writeReg64 (.gpr 9) offset).setPC (entry + 4)
  let ring := (s.writeReg64 (.gpr 9) base).setPC (entry + 8)
  let descriptor := (s.writeReg64 (.gpr 9) address).setPC (entry + 12)
  let stored := ((s.writeReg64 (.gpr 9) address).setMem (pairMemory s)).setPC (entry + 16)
  let program := descriptorProgram entry
  have pairGrants : s.mem.canWrite address 8 = true ∧ s.mem.canWrite (address + 8) 8 = true := by
    change s.mem.canWrite address 16 = true at pairWrite
    unfold Memory.canWrite at pairWrite ⊢
    rw [show (16 : Nat) = 8 + 8 by decide, permSplit, Bool.and_eq_true] at pairWrite
    exact pairWrite
  have h0 : program.evalInst descriptorInstructions[0] s = loaded := by
    change s.mem.canRead (s.regs.regs 19#5 + 2192#64) 8 = true at read
    simp [program, descriptorInstructions, loaded, offset, memoryInput, pc,
      Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
      RegFile.read, read]
  have h1 : program.evalInst descriptorInstructions[1] loaded = ring := by
    simp [program, descriptorInstructions, ring, loaded, base, Program.evalInst,
      execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64, addClear,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc]
    congr
    funext i
    by_cases atX9 : i = 9#5 <;> simp [atX9]
  have h2 : program.evalInst descriptorInstructions[2] ring = descriptor := by
    simp [program, descriptorInstructions, ring, descriptor, base, address, descriptorAddress,
      offset, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      addClear, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc]
    congr
    funext i
    by_cases atX9 : i = 9#5 <;> simp [atX9]
  have h3 : program.evalInst descriptorInstructions[3] descriptor = stored := by
    have first : s.mem.canWrite address 8 = true := pairGrants.1
    have second : s.mem.canWrite (address + 8#64) 8 = true := pairGrants.2
    simp [program, descriptorInstructions, descriptor, stored, pairMemory, Program.evalInst,
      execInstWithSvc, execStp, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, State.setMem, RegFile.read,
      RegFile.write, BitVec.add_assoc, first, second]
    rfl
  have h4 : program.evalInst descriptorInstructions[4] stored = descriptorResult s := by
    change ((s.mem.write64 (descriptorAddress s) 0#64).write64
      (descriptorAddress s + 8#64) 0#64).canWrite (address + 16#64) 8 = true at lastWrite
    simp [program, descriptorInstructions, stored, descriptorResult, Program.evalInst,
      execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, State.setMem, RegFile.read,
      RegFile.write, BitVec.add_assoc, lastWrite, pc, pairMemory]
    exact ⟨rfl, rfl⟩
  have atIndex (i : Fin descriptorWords.length) :
      program.fetchMem (if i.val = 4 then pairMemory s else s.mem)
        (siteAddress entry i.val) =
      some (descriptorInstructions[i.val]'(by exact i.isLt)) := by
    obtain ⟨aligned, executable, word⟩ := code i
    exact fetchSite i aligned executable word
  have execute {before after : State} {inst : Instr}
      (go : before.status = .Running)
      (fetched : program.fetchMem before.mem before.pc = some inst)
      (effect : program.evalInst inst before = after) : Step program before after := by
    rw [← effect]
    exact .exec go fetched
  refine .next (execute running ?_ h0) (.next (execute running ?_ h1)
    (.next (execute running ?_ h2) (.next (execute running ?_ h3)
      (.next (execute running ?_ h4) (.done (descriptorResult s))))))
  · simpa [pc, siteAddress] using atIndex ⟨0, by decide⟩
  · exact atIndex ⟨1, by decide⟩
  · exact atIndex ⟨2, by decide⟩
  · exact atIndex ⟨3, by decide⟩
  · exact atIndex ⟨4, by decide⟩

end Quic.ConnNew.ARM64
