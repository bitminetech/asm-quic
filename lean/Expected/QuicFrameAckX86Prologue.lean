import Expected.QuicFrameAckShared
import Expected.QuicFrameAckX86Frame
import Expected.QuicFrameAckX86Start

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 11000000

def initLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + 1,1,[(.write,cell p b 200,8)]⟩,
   ⟨b.entry + 2,2,[(.write,cell p b 192,8)]⟩,
   ⟨b.entry + 4,2,[(.write,cell p b 184,8)]⟩,
   ⟨b.entry + 6,2,[(.write,cell p b 176,8)]⟩,
   ⟨b.entry + 8,2,[(.write,cell p b 168,8)]⟩,
   ⟨b.entry + 10,7,[]⟩]

end Quic.FrameAck.X86_64
