import Proofs.QuicTlsHashARM64RestoreFP
import Proofs.QuicTlsHashARM64PrologueMemory
namespace Quic.TlsHash.ARM64
open Arm64

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem restore_saved_register (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canRead (s.sp + BitVec.ofNat 64 (8*n)) 8 = true)
    (r : Nat) (hr : r < 10) :
    (restoreFull base s).readReg64 (.gpr (BitVec.ofNat 5 (19+r))) =
      s.mem.read64 (slot s.sp (r+2)) := by
  let s1 := (loadPair s (s.sp + 80) (.gpr 27) (.gpr 28)).advancePC
  have step1 : restoreOne base s 80 (.gpr 27) (.gpr 28) = s1 := by
    have sp : s.sp = s.sp := by rfl
    have mem : s.mem = s.mem := by rfl
    unfold restoreOne s1
    rw [load_offset base s 80 (.gpr 27) (.gpr 28)
      (by simpa [State.spAligned, sp] using aligned)
      (by simpa [sp, mem] using grants 10 (by decide))
      (by simpa [sp, mem, BitVec.add_assoc] using grants 11 (by decide)), sp]
  let s2 := (loadPair s1 (s.sp + 64) (.gpr 25) (.gpr 26)).advancePC
  have step2 : restoreOne base s1 64 (.gpr 25) (.gpr 26) = s2 := by
    have sp : s1.sp = s.sp := by rfl
    have mem : s1.mem = s.mem := by rfl
    unfold restoreOne s2
    rw [load_offset base s1 64 (.gpr 25) (.gpr 26)
      (by simpa [State.spAligned, sp] using aligned)
      (by simpa [sp, mem] using grants 8 (by decide))
      (by simpa [sp, mem, BitVec.add_assoc] using grants 9 (by decide)), sp]
  let s3 := (loadPair s2 (s.sp + 48) (.gpr 23) (.gpr 24)).advancePC
  have step3 : restoreOne base s2 48 (.gpr 23) (.gpr 24) = s3 := by
    have sp : s2.sp = s.sp := by rfl
    have mem : s2.mem = s.mem := by rfl
    unfold restoreOne s3
    rw [load_offset base s2 48 (.gpr 23) (.gpr 24)
      (by simpa [State.spAligned, sp] using aligned)
      (by simpa [sp, mem] using grants 6 (by decide))
      (by simpa [sp, mem, BitVec.add_assoc] using grants 7 (by decide)), sp]
  let s4 := (loadPair s3 (s.sp + 32) (.gpr 21) (.gpr 22)).advancePC
  have step4 : restoreOne base s3 32 (.gpr 21) (.gpr 22) = s4 := by
    have sp : s3.sp = s.sp := by rfl
    have mem : s3.mem = s.mem := by rfl
    unfold restoreOne s4
    rw [load_offset base s3 32 (.gpr 21) (.gpr 22)
      (by simpa [State.spAligned, sp] using aligned)
      (by simpa [sp, mem] using grants 4 (by decide))
      (by simpa [sp, mem, BitVec.add_assoc] using grants 5 (by decide)), sp]
  let s5 := (loadPair s4 (s.sp + 16) (.gpr 19) (.gpr 20)).advancePC
  have step5 : restoreOne base s4 16 (.gpr 19) (.gpr 20) = s5 := by
    have sp : s4.sp = s.sp := by rfl
    have mem : s4.mem = s.mem := by rfl
    unfold restoreOne s5
    rw [load_offset base s4 16 (.gpr 19) (.gpr 20)
      (by simpa [State.spAligned, sp] using aligned)
      (by simpa [sp, mem] using grants 2 (by decide))
      (by simpa [sp, mem, BitVec.add_assoc] using grants 3 (by decide)), sp]
  have sp : s5.sp = s.sp := by rfl
  have mem : s5.mem = s.mem := by rfl
  unfold restoreFull restoreFive
  simp only [step1, step2, step3, step4, step5]
  rw [return_instruction, load_last base s5
    (by simpa [State.spAligned, sp] using aligned)
    (by simpa [sp, mem] using grants 0 (by decide))
    (by simpa [sp, mem] using grants 1 (by decide)), sp]
  have index : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [s5, s4, s3, s2, s1, loadPair, slot, State.setPC, State.advancePC, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
end Quic.TlsHash.ARM64
