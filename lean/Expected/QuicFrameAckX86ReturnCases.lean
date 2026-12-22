import Expected.QuicFrameAckX86Position

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

def successLog (b : Buffers) : List Event :=
  [⟨b.entry+718,2,[]⟩,
   ⟨b.entry+720,2,[]⟩]

def malformedLog (b : Buffers) : List Event :=
  [⟨b.entry+722,5,[]⟩,
   ⟨b.entry+727,2,[]⟩]

def violationLog (b : Buffers) : List Event :=
  [⟨b.entry+729,5,[]⟩]

end Quic.FrameAck.X86_64
