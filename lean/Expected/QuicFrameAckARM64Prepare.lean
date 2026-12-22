import Expected.QuicFrameAckARM64Arguments
import Expected.QuicFrameAckClip

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstPrepareLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+192,4,[(.write,cell os.profile b 128,8)]⟩,
   ⟨b.entry+196,4,[]⟩,
   ⟨b.entry+200,4,[]⟩,
   ⟨b.entry+204,4,[]⟩,
   ⟨b.entry+208,4,[]⟩,
   ⟨b.entry+212,4,[(.write,cell os.profile b 104,8)]⟩,
   ⟨b.entry+216,4,[]⟩,
   ⟨b.entry+220,4,[]⟩]

def extraPrepareLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+340,4,[(.write,cell os.profile b 144,8)]⟩,
   ⟨b.entry+344,4,[]⟩,
   ⟨b.entry+348,4,[]⟩,
   ⟨b.entry+352,4,[]⟩,
   ⟨b.entry+356,4,[]⟩,
   ⟨b.entry+360,4,[(.write,cell os.profile b 112,8)]⟩,
   ⟨b.entry+364,4,[]⟩,
   ⟨b.entry+368,4,[]⟩]

end Quic.FrameAck.ARM64
