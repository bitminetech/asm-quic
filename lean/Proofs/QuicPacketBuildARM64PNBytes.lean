import Proofs.QuicPacketBuildPN
import Proofs.QuicPacketBuildARM64PNSites

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

def swapped (v : Address) := (((Arm64.rev32_64 ((v.setWidth 32).setWidth 64)).setWidth 32).setWidth 64).setWidth 32

theorem pnWrite (mem : Arm64.Memory) (b : Buffers) (n : Nat) (v : Address) :
    mem.write32 (b.atByte n) (swapped v) =
      (((mem.write8 (b.atByte n) (pnByte v 24).toBitVec).write8 (b.atByte (n+1)) (pnByte v 16).toBitVec).write8
        (b.atByte (n+2)) (pnByte v 8).toBitVec).write8 (b.atByte (n+3)) (pnByte v 0).toBitVec := by
  have h0 : BitVec.extractLsb' 0 8 (swapped v) = (pnByte v 24).toBitVec := by
    change BitVec.extractLsb' 0 8 (swapped v) = (v >>> 24).setWidth 8
    unfold swapped Arm64.rev32_64
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofNat] <;>
      first | rfl | (repeat rw [BitVec.getElem_append]; simp)
  have h1 : BitVec.extractLsb' 8 8 (swapped v) = (pnByte v 16).toBitVec := by
    change BitVec.extractLsb' 8 8 (swapped v) = (v >>> 16).setWidth 8
    unfold swapped Arm64.rev32_64
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofNat] <;>
      first | rfl | (repeat rw [BitVec.getElem_append]; simp)
  have h2 : BitVec.extractLsb' 16 8 (swapped v) = (pnByte v 8).toBitVec := by
    change BitVec.extractLsb' 16 8 (swapped v) = (v >>> 8).setWidth 8
    unfold swapped Arm64.rev32_64
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofNat] <;>
      first | rfl | (repeat rw [BitVec.getElem_append]; simp)
  have h3 : BitVec.extractLsb' 24 8 (swapped v) = (pnByte v 0).toBitVec := by
    change BitVec.extractLsb' 24 8 (swapped v) = (v >>> 0).setWidth 8
    unfold swapped Arm64.rev32_64
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofNat] <;>
      first | rfl | (repeat rw [BitVec.getElem_append]; simp)
  simp only [Arm64.Memory.write32,BitVec.add_zero,h0,h1,h2,h3]
  rw [← atByte_next b (n+2),← atByte_next b (n+1),← atByte_next b n]
  simp only [BitVec.add_assoc]
  rfl

end Quic.PacketBuild.ARM64
