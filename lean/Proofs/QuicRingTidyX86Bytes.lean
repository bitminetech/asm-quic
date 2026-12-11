import Expected.QuicRingTidyX86Bytes
import Proofs.QuicRingTidyX86
import Proofs.QuicRingTidyByteBridge
import Std.Tactic.BVDecide

namespace Quic.RingTidy.X86_64

open X86

set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

private def packed (b : Nat → BitVec 8) : Val :=
  let put (hi : Val) (lo : BitVec 8) : Val := (hi <<< (8 : Nat)) ||| lo.setWidth 64
  put (put (put (put (put (put (put (put 0 (b 7)) (b 6)) (b 5)) (b 4)) (b 3)) (b 2)) (b 1)) (b 0)

private theorem packedWord (b : Nat → BitVec 8) : packed b = wordBytes b := by
  have zero : (0 : Val) <<< (8 : Nat) = 0 := rfl
  unfold packed wordBytes
  dsimp only
  rw [zero, show (0 : Val) ||| (b 7).setWidth 64 = (b 7).setWidth 64 from BitVec.zero_or]
  simp only [← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, BitVec.setWidth_eq]

private theorem readWord (m : Mem) (a : Val) : m.readSize .q a = machineWord m.read a := by
  have normal : m.readSize .q a = packed (fun i => m.read (a + BitVec.ofNat 64 i)) := by
    simp only [Mem.readSize, Size.bytes, Mem.readN, packed, BitVec.add_zero, BitVec.add_assoc]
    rfl
  rw [normal, packedWord]
  rfl

private theorem addrBeq (a b c : Val) : (a + b == a + c) = (b == c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro same
    bv_omega
  · intro same
    rw [same]

private theorem addrBeqZero (a b : Val) : (a + b == a) = (b == 0) := by
  have same := addrBeq a b (0#64)
  simpa only [BitVec.add_zero] using same

private theorem writeWord (m : Mem) (address value : Val) :
    (m.writeSize .q address value).read = machineStore m.read address value := by
  apply machineStore_agrees
  · intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Mem.read, Mem.writeSize, Size.bytes, Mem.writeN, Mem.write, List.find?,
        BitVec.add_assoc, BitVec.ushiftRight_eq', BitVec.toNat_ofNat, BitVec.shiftRight_add,
        addrBeq, addrBeqZero] <;> rfl
  · intro a separated
    have h0 := separated 0 (by decide)
    have h1 := separated 1 (by decide)
    have h2 := separated 2 (by decide)
    have h3 := separated 3 (by decide)
    have h4 := separated 4 (by decide)
    have h5 := separated 5 (by decide)
    have h6 := separated 6 (by decide)
    have h7 := separated 7 (by decide)
    have h0' : (address == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm (by simpa using h0))
    have h1' := beq_eq_false_iff_ne.mpr (Ne.symm h1)
    have h2' := beq_eq_false_iff_ne.mpr (Ne.symm h2)
    have h3' := beq_eq_false_iff_ne.mpr (Ne.symm h3)
    have h4' := beq_eq_false_iff_ne.mpr (Ne.symm h4)
    have h5' := beq_eq_false_iff_ne.mpr (Ne.symm h5)
    have h6' := beq_eq_false_iff_ne.mpr (Ne.symm h6)
    have h7' := beq_eq_false_iff_ne.mpr (Ne.symm h7)
    simp [Mem.read, Mem.writeSize, Size.bytes, Mem.writeN, Mem.write, List.find?,
      BitVec.add_assoc, h0', h1', h2', h3', h4', h5', h6', h7']

private theorem maskLive (word : Val) :
    (word &&& 0x1000000#64 != 0#64) = word.getLsbD 24 :=
  mask_bit word 24 (by decide)

private theorem addressLive (s : Cpu) : slotLive s = machineLive s.mem.read s.regs.rsi := by
  funext i
  unfold slotLive slotAddress machineLive
  rw [readWord, maskLive, BitVec.add_comm (BitVec.ofNat 64 i <<< (7 : Nat)) s.regs.rsi]

private theorem memoryProjection (s : Cpu) :
    (referenceMemory s).read = machineAfter s.mem.read (s.regs.rdi) (s.regs.rsi) := by
  simp only [referenceMemory, referenceHead, referenceCount, capacity, initialHead, initialCount, writeWord, addressLive, readWord, machineAfter]

theorem byte_correspondence : ByteCorrespondenceExpected := by
  intro base s metaExtent recordExtent bytes entry layout
  obtain ⟨events, after, path, pc, status, _, memory, _⟩ := execution base s entry
  refine ⟨events, after, path, pc, status, ?_⟩
  intro a bound
  rw [memory, memoryProjection]
  exact portable_bridge s.mem.read s.regs.rdi s.regs.rsi metaExtent recordExtent layout a bound

end Quic.RingTidy.X86_64
