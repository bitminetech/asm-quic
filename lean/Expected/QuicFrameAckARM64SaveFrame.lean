import Expected.QuicFrameAckARM64Frame
import Expected.QuicFrameAckARM64Start
import Expected.QuicFrameAckShared

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def initLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + 4,4,[]⟩,
   ⟨b.entry + 8,4,[(.write,cell p b 16,16)]⟩,
   ⟨b.entry + 12,4,[(.write,cell p b 32,16)]⟩,
   ⟨b.entry + 16,4,[(.write,cell p b 48,16)]⟩,
   ⟨b.entry + 20,4,[(.write,cell p b 64,16)]⟩,
   ⟨b.entry + 24,4,[(.write,cell p b 80,16)]⟩]

end Quic.FrameAck.ARM64
