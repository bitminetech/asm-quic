import Expected.QuicCloseTimerARM64Suffix
import Expected.QuicFrameAckARM64ByteSites
import Expected.QuicTPWriteARM64Children
import Expected.QuicTlsAppendARM64

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open Quic.Vget (relativeAddress)
open Arm64
variable {k : ReadKind} {cur last : Address} {i : Nat}

def byteLog (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (byteOffset k + 0),4,[(.read,relativeAddress cur i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 4),4,[(.write,relativeAddress (b.slot p) i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 8),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 12),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 16),4,[]⟩]

end Quic.FrameAck.ARM64
