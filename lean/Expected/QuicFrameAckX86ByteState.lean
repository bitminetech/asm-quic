import Expected.QuicFrameAckX86ByteSites
import Expected.QuicTPIntX86_64LeafFlags
import Expected.QuicTPIntX86_64PublicationTrace
import Expected.QuicTPWriteX86Children
import X86.Theorems

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open Quic.Vget (relativeAddress)
variable {k : ReadKind} {cur last : Address} {i : Nat}

def byteLog (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (byteOffset k + 0),4,[(.read,relativeAddress cur i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 4),5,[(.write,relativeAddress (b.slot p) i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 9),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 12),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (byteOffset k + 15),2,[]⟩]

end Quic.FrameAck.X86_64
