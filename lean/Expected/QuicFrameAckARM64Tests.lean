import Expected.QuicFrameAckARM64Stage

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstStatusLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+260,4,[]⟩]

def firstPointerLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+288,4,[]⟩]

def extraStatusLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+408,4,[]⟩]

def extraPointerLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+428,4,[]⟩]

end Quic.FrameAck.ARM64
