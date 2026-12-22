import Expected.QuicFrameAckARM64ABI
import Expected.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def restoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+636,4,[(.read,cell p b 80,16)]⟩,
   ⟨b.entry+640,4,[(.read,cell p b 64,16)]⟩,
   ⟨b.entry+644,4,[(.read,cell p b 48,16)]⟩,
   ⟨b.entry+648,4,[(.read,cell p b 32,16)]⟩,
   ⟨b.entry+652,4,[(.read,cell p b 16,16)]⟩,
   ⟨b.entry+656,4,[(.read,cell p b 0,16)]⟩,
   ⟨b.entry+660,4,[]⟩]

end Quic.FrameAck.ARM64
