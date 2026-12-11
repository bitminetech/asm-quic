import Expected.QuicConnNewHistoryARM64

namespace Quic.ConnNew.ARM64

open Arm64

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem descriptor_decode : DecodeExpected := by
  unfold DecodeExpected
  decide +kernel

private theorem addClear (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem permSplit (m : Memory) (f : Option Perm → Bool) (addr : Address)
    (first last : Nat) :
    m.allPerm f addr (first + last) =
      (m.allPerm f addr first && m.allPerm f (addr + BitVec.ofNat 64 first) last) := by
  induction first generalizing addr with
  | zero => simp [Memory.allPerm]
  | succ first ih =>
    rw [Nat.succ_add]
    have addressStep : addr + 1#64 + BitVec.ofNat 64 first =
        addr + BitVec.ofNat 64 (first + 1) := by
      rw [BitVec.add_assoc, BitVec.add_comm (1#64), ← BitVec.ofNat_add]
    simp [Memory.allPerm, ih, addressStep, Bool.and_assoc]

theorem descriptor_memory : MemoryExpected := by
  intro entry s read pairWrite lastWrite
  change s.mem.canRead (s.regs.regs 19#5 + 2192#64) 8 = true at read
  let addr := s.regs.regs 27#5 + s.mem.read64 (s.regs.regs 19#5 + 2192#64) +
    (s.regs.regs 0#5 <<< 7)
  change s.mem.canWrite addr 16 = true at pairWrite
  change ((s.mem.write64 addr 0).write64 (addr + 8) 0).canWrite (addr + 16) 8 = true at lastWrite
  have both : s.mem.canWrite addr 8 = true ∧ s.mem.canWrite (addr + 8) 8 = true := by
    unfold Memory.canWrite at pairWrite ⊢
    rw [show (16 : Nat) = 8 + 8 by decide, permSplit, Bool.and_eq_true] at pairWrite
    exact pairWrite
  obtain ⟨firstWrite, secondWrite⟩ := both
  change s.mem.canWrite (addr + 8#64) 8 = true at secondWrite
  change ((s.mem.write64 addr 0#64).write64 (addr + 8#64) 0#64).canWrite
    (addr + 16#64) 8 = true at lastWrite
  simp only [addr, BitVec.add_assoc] at firstWrite secondWrite lastWrite
  simp [descriptorInstructions, descriptorResult, memoryInput, descriptorAddress,
    Program.evalInst, execInstWithSvc, execLdr, execAddSubShift, evalAddSub, shiftVal,
    shift64, execStp, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, MemWidth.bytes, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, State.setPC, State.setMem, State.setPState,
    RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, addClear,
    read, firstWrite, secondWrite, lastWrite, BitVec.add_assoc]
  congr
  funext i
  by_cases atX9 : i = 9#5 <;> simp [atX9]

end Quic.ConnNew.ARM64
