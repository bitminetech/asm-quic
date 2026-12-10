import Expected.QuicHpMaskARM64Output
import Proofs.QuicHpMaskARM64Call
import Std.Tactic.BVDecide

namespace Quic.HpMask.ARM64
open Arm64

private theorem read8_write8 (m : Memory) (p q : Address) (v : BitVec 8) :
    (m.write8 p v).read8 q = if q = p then v else m.read8 q := by
  by_cases same : q = p
  · subst q
    simp [Memory.read8, Memory.write8]
  · simp [Memory.read8, Memory.write8, same]

private theorem extractByte0 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 8 = b0 := by bv_decide

private theorem extractByte1 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 8 = b1 := by bv_decide

private theorem extractByte2 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 16 8 = b2 := by bv_decide

private theorem extractByte3 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 24 8 = b3 := by bv_decide

private theorem extractByte4 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 32 8 = b4 := by bv_decide

private theorem extractByte5 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 40 8 = b5 := by bv_decide

private theorem extractByte6 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 48 8 = b6 := by bv_decide

private theorem extractByte7 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' 56 8 = b7 := by bv_decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem copy_bytes (m : Memory) (mask src : Address) (i : Nat) (lt : i < 16) :
    ((m.write64 mask (m.read64 src)).write64 (mask + 8#64) (m.read64 (src + 8#64))).read8
      (mask + BitVec.ofNat 64 i) = m.read8 (src + BitVec.ofNat 64 i) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [h, Memory.write64, read8_write8, Memory.read64, BitVec.add_assoc] <;>
    simp only [extractByte0, extractByte1, extractByte2, extractByte3,
      extractByte4, extractByte5, extractByte6, extractByte7]


private theorem copy_memory_bytes (s : State) :
    readBlock (memoryBytes (copyMemory s)) (s.readReg64 (.gpr 20)) =
      readBlock (memoryBytes s.mem) (s.sp + 64#64) := by
  let mask := s.readReg64 (.gpr 20)
  refine Vector.ext (xs := readBlock (memoryBytes (copyMemory s)) mask)
    (ys := readBlock (memoryBytes s.mem) (s.sp + 64#64)) ?_
  intro i h
  simp only [readBlock, Vector.getElem_ofFn, memoryBytes]
  change UInt8.ofBitVec ((copyMemory s).read8 (mask + BitVec.ofNat 64 i)) = _
  have bytes := copy_bytes s.mem mask (s.sp + 64#64) i h
  simp only [copyMemory, Memory.readSized, Memory.writeSized, mask, BitVec.add_assoc] at bytes ⊢
  exact congrArg UInt8.ofBitVec bytes

private theorem successful_commit (s : State) (ready : copyReady s) (success : s.readReg64 .x0 = 0#64) :
    (commitMask s).mem = copyMemory s := by
  have effect := commit_mask s (fun _ => ready)
  have mem : (commitMask s).mem =
      (if s.readReg64 .x0 = 0#64 then copyMemory s else s.mem) := effect.2.2.2.2
  simpa only [if_pos success] using mem

theorem copy_block_bytes : CopyBlockExpected := by
  intro s ready success
  have mem := successful_commit s ready success
  rw [mem]
  exact copy_memory_bytes s

end Quic.HpMask.ARM64
