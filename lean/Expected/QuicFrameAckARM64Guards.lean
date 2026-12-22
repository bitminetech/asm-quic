import Expected.QuicFrameAckARM64ByteState

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+176,4,[]⟩,
   ⟨b.entry+180,4,[]⟩,
   ⟨b.entry+184,4,[]⟩,
   ⟨b.entry+188,4,[]⟩]

def extraGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+324,4,[]⟩,
   ⟨b.entry+328,4,[]⟩,
   ⟨b.entry+332,4,[]⟩,
   ⟨b.entry+336,4,[]⟩]

end Quic.FrameAck.ARM64
