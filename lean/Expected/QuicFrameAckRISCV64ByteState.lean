import Expected.QuicFrameAckRISCV64ByteSites

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

open Quic.Vget (relativeAddress)
variable {k : ReadKind} {cur last : Address} {i : Nat}

def byteLog (k : ReadKind) (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (byteOffset k + 0),fetchWidth (address b.entry (byteOffset k + 0)) (byteOffset k + 0),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 4),fetchWidth (address b.entry (byteOffset k + 4)) (byteOffset k + 4),[(.read,relativeAddress cur i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 8),fetchWidth (address b.entry (byteOffset k + 8)) (byteOffset k + 8),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 12),fetchWidth (address b.entry (byteOffset k + 12)) (byteOffset k + 12),[(.write,relativeAddress (b.slot .linuxRV) i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 16),fetchWidth (address b.entry (byteOffset k + 16)) (byteOffset k + 16),[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 18),fetchWidth (address b.entry (byteOffset k + 18)) (byteOffset k + 18),[]⟩]

end Quic.FrameAck.RISCV64
