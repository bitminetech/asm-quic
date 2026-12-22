import Expected.QuicFrameAckX86Guards

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstArgumentsLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+280,5,[]⟩,
   ⟨b.entry+285,5,[]⟩,
   ⟨b.entry+290,5,[]⟩]

def extraArgumentsLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+461,5,[]⟩,
   ⟨b.entry+466,5,[]⟩,
   ⟨b.entry+471,5,[]⟩]

end Quic.FrameAck.X86_64
