import Expected.QuicRingTidyRVBytes
import Proofs.QuicRingTidyRVFull
import Proofs.QuicRingTidyByteBridge
import Proofs.RISCV64WordRAM
import Std.Tactic.BVDecide

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxHeartbeats 650000

private theorem mappedWord (mapping : LinuxMapping) (a : Address) :
    mappedBytes mapping a 8 = machineWord mapping.byteAt a := by
  simp only [mappedBytes, machineWord, wordBytes, BitVec.add_assoc, BitVec.add_zero]
  rfl

private theorem maskLive (word : Address) :
    (((word >>> (24 : Nat)) &&& 1) != 0) = word.getLsbD 24 := by
  have low (word : Address) : (word &&& 1 != 0) = word.getLsbD 0 := mask_bit word 0 (by decide)
  rw [low, BitVec.getLsbD_ushiftRight]

private theorem liveProjection (mapping : LinuxMapping) (ring : Address) :
    mappedLive mapping ring = machineLive mapping.byteAt ring := by
  funext i
  simp only [mappedLive, machineLive, mappedWord]
  exact maskLive _

private theorem virtualPhysicalPatch {c : Call} (view : VirtualBytes c) (s : RAMMachine)
    (virtual physical value : Address)
    (written : ∀ i, i < 8 →
      let a := virtual + BitVec.ofNat 64 i
      view.visible a = true ∧ view.physical a = physical + BitVec.ofNat 64 i)
    (framed : ∀ a, view.visible a = true →
      (∀ i, i < 8 → a ≠ virtual + BitVec.ofNat 64 i) →
      ∀ i, i < 8 → view.physical a ≠ physical + BitVec.ofNat 64 i) :
    view.read (patchWord s physical value) = machineStore (view.read s) virtual value := by
  apply machineStore_agrees
  · intro i bound
    obtain ⟨visible, placed⟩ := written i bound
    unfold VirtualBytes.read physicalRead
    rw [if_pos visible, placed, patchWord_byte _ _ _ i bound]
    rfl
  · intro a outside
    unfold VirtualBytes.read physicalRead
    by_cases yes : view.visible a = true
    · rw [if_pos yes, if_pos yes]
      rw [patchWord_outside]
      intro i bound same
      exact framed a yes outside i bound (BitVec.eq_of_toNat_eq same)
    · rw [if_neg yes, if_neg yes]

private theorem memoryProjection (c : Call) (view : VirtualBytes c) :
    view.read (patchWord (patchWord c.entry c.headPhysical c.finalHead)
      c.countPhysical c.finalCount) = machineAfter c.mapping.byteAt c.metadata c.records := by
  rw [virtualPhysicalPatch view _ (c.metadata + 16) _ _ view.countBytes view.outsideCount]
  rw [virtualPhysicalPatch view _ (c.metadata + 8) _ _ view.headBytes view.outsideHead]
  have initial : view.read c.entry = c.mapping.byteAt := by
    funext a
    unfold VirtualBytes.read
    by_cases visible : view.visible a = true
    · rw [if_pos visible, view.initial a visible]
    · rw [if_neg visible]
  have zero : c.metadata + (0 : Address) = c.metadata := BitVec.add_zero _
  simp only [initial, Call.finalHead, Call.finalCount, Call.capacity, Call.head, Call.count,
    mappedWord, liveProjection, machineAfter, zero]

theorem byte_correspondence : ByteCorrespondenceExpected := by
  intro c view metaExtent recordExtent bytes entry layout
  obtain ⟨steps, after, run, _, pc, status, _, mem⟩ := full_execution c entry
  refine ⟨steps, after, run, pc, status, ?_⟩
  intro a valid visible
  have readEq : view.read after = view.read (patchWord (patchWord c.entry c.headPhysical c.finalHead)
        c.countPhysical c.finalCount) := by
    funext virt
    simp only [VirtualBytes.read, physicalRead, mem]
  rw [readEq, memoryProjection]
  exact portable_bridge c.mapping.byteAt c.metadata c.records metaExtent recordExtent layout a valid

end Quic.RingTidy.RISCV64
