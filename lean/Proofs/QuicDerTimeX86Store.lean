import Proofs.QuicHeapAllocX86Memory
import Proofs.QuicDerTimeX86Advance
import Proofs.QuicDerTimeStore

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem byteAt (m : Mem) (a : Address) :
    bytes m a.toNat = UInt8.ofBitVec (m.read a) :=
  Quic.StreamAdvance.X86_64.bytes_address m a

theorem copyPair (mem : Mem) (src dst : Address) (rax : Address)
    (fit : src.toNat + 2 ≤ 2^64) (room : dst.toNat + 2 ≤ 2^64) :
    bytes (mem.writeSize .w dst (Value.trunc .w (Value.writeView .w rax (mem.readSize .w src)))) =
      transfer (bytes mem) src dst 2 := by
  let v := Value.trunc .w (Value.writeView .w rax (mem.readSize .w src))
  funext j
  have eq := Quic.HeapAlloc.X86_64.writeN_bytes mem dst.toNat v 2 (by decide) room j
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  refine eq.trans ?_
  change (if _ then _ else bytes mem j) = transfer (bytes mem) src dst 2 j
  unfold transfer
  split
  · next hj =>
      have a : (src + 1).toNat = src.toNat+1 := by
        rw [BitVec.toNat_add,show (1 : Address).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
      have pair : j-dst.toNat = 0 ∨ j-dst.toNat = 1 := by omega
      rcases pair with first|last
      · rw [first,Nat.add_zero,byteAt]
        apply congrArg UInt8.ofBitVec
        simp [v,Value.trunc,Value.writeView,Mem.readSize,Mem.readN,Size.mask,Size.bytes]
        exact BitVec.and_allOnes
      · rw [last,←a,byteAt]
        apply congrArg UInt8.ofBitVec
        simp [v,Value.trunc,Value.writeView,Mem.readSize,Mem.readN,Size.mask,Size.bytes]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_setWidth]
  · rfl

end Quic.DerTime.X86_64
