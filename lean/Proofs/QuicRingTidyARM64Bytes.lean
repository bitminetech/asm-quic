import Expected.QuicRingTidyARM64Bytes
import Proofs.QuicRingTidyARM64
import Proofs.QuicRingTidyByteBridge
import Std.Tactic.BVDecide

namespace Quic.RingTidy.ARM64

open Arm64

set_option maxHeartbeats 650000

private theorem readWord (m : Memory) (a : Word) : m.read64 a = machineWord m.read8 a := rfl

private theorem writeWord (m : Memory) (address value : Word) :
    (m.write64 address value).read8 = machineStore m.read8 address value := by
  apply machineStore_agrees
  · intro i hi
    rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Memory.read8, Memory.write64, Memory.write8] <;> bv_omega
  · intro a separated
    have h0 := separated 0 (by decide)
    have h1 := separated 1 (by decide)
    have h2 := separated 2 (by decide)
    have h3 := separated 3 (by decide)
    have h4 := separated 4 (by decide)
    have h5 := separated 5 (by decide)
    have h6 := separated 6 (by decide)
    have h7 := separated 7 (by decide)
    simp only [Memory.read8, Memory.write64, Memory.write8, if_neg h0, if_neg h1, if_neg h2,
      if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7]

private theorem addressLive (s : State) : slotLive s = machineLive s.mem.read8 (records s) := by
  funext i
  simp only [slotLive, slotInfoAddress, machineLive, readWord]

private theorem memoryProjection (s : State) :
    (referenceMemory s).read8 = machineAfter s.mem.read8 (metadata s) (records s) := by
  have zero : metadata s + (0 : Word) = metadata s := BitVec.add_zero _
  simp only [referenceMemory, referenceHead, referenceCount, word, writeWord, addressLive, readWord,
    machineAfter, zero]

theorem byte_correspondence : ByteCorrespondenceExpected := by
  intro base s metaExtent recordExtent bytes entry layout
  obtain ⟨events, after, path, pc, _, status, memory, _⟩ := execution base s entry
  refine ⟨events, after, path, pc, status, ?_⟩
  intro a bound
  rw [memory, memoryProjection]
  exact portable_bridge s.mem.read8 (metadata s) (records s) metaExtent recordExtent layout a bound

end Quic.RingTidy.ARM64
