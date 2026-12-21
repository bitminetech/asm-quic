import Proofs.QuicPacketBuildPN
import Proofs.QuicPacketBuildX86PNSites

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

def swapped (v : Address) := Value.trunc .d (Value.writeView .d v (Value.bswap .d (Value.trunc .d v)))

theorem pnWrite (mem : Mem) (b : Buffers) (n : Nat) (v : Address) :
    mem.writeSize .d (b.atByte n) (swapped v) =
      (((mem.write (b.atByte n) (pnByte v 24).toBitVec).write (b.atByte (n+1)) (pnByte v 16).toBitVec).write
        (b.atByte (n+2)) (pnByte v 8).toBitVec).write (b.atByte (n+3)) (pnByte v 0).toBitVec := by
  have h0 : ((swapped v).setWidth 8) = (pnByte v 24).toBitVec := by
    change ((swapped v).setWidth 8) = (v >>> 24).setWidth 8
    unfold swapped Value.writeView Value.bswap Value.byteRev Value.trunc
    rw [show List.range Size.d.bytes = [0,1,2,3] by decide]
    simp only [List.foldl_cons,List.foldl_nil,Size.mask,Size.bytes]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofNat] <;>
      first | rfl | (repeat rw [BitVec.getElem_append]; simp)
  have h1 : ((swapped v >>> 8).setWidth 8) = (pnByte v 16).toBitVec := by
    change ((swapped v >>> 8).setWidth 8) = (v >>> 16).setWidth 8
    unfold swapped Value.writeView Value.bswap Value.byteRev Value.trunc
    rw [show List.range Size.d.bytes = [0,1,2,3] by decide]
    simp only [List.foldl_cons,List.foldl_nil,Size.mask,Size.bytes]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofNat] <;>
      first | rfl | (repeat rw [BitVec.getElem_append]; simp)
  have h2 : ((swapped v >>> 8 >>> 8).setWidth 8) = (pnByte v 8).toBitVec := by
    change ((swapped v >>> 8 >>> 8).setWidth 8) = (v >>> 8).setWidth 8
    unfold swapped Value.writeView Value.bswap Value.byteRev Value.trunc
    rw [show List.range Size.d.bytes = [0,1,2,3] by decide]
    simp only [List.foldl_cons,List.foldl_nil,Size.mask,Size.bytes]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofNat] <;>
      first | rfl | (repeat rw [BitVec.getElem_append]; simp)
  have h3 : ((swapped v >>> 8 >>> 8 >>> 8).setWidth 8) = (pnByte v 0).toBitVec := by
    change ((swapped v >>> 8 >>> 8 >>> 8).setWidth 8) = (v >>> 0).setWidth 8
    unfold swapped Value.writeView Value.bswap Value.byteRev Value.trunc
    rw [show List.range Size.d.bytes = [0,1,2,3] by decide]
    simp only [List.foldl_cons,List.foldl_nil,Size.mask,Size.bytes]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofNat] <;>
      first | rfl | (repeat rw [BitVec.getElem_append]; simp)
  change ((((mem.write (b.atByte n) ((swapped v).setWidth 8)).write (b.atByte n+1) ((swapped v >>> 8).setWidth 8)).write
    (b.atByte n+1+1) ((swapped v >>> 8 >>> 8).setWidth 8)).write (b.atByte n+1+1+1) ((swapped v >>> 8 >>> 8 >>> 8).setWidth 8)) = _
  rw [h0,h1,h2,h3,atByte_next,atByte_next,atByte_next]

end Quic.PacketBuild.X86_64
