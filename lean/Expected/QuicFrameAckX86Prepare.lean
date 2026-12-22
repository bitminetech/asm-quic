import Expected.QuicFrameAckClip
import Expected.QuicFrameAckX86Arguments

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstPrepareLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+227,5,[(.write,cell os.profile b 64,8)]⟩,
   ⟨b.entry+232,5,[(.write,cell os.profile b 72,8)]⟩,
   ⟨b.entry+237,3,[]⟩,
   ⟨b.entry+240,3,[]⟩,
   ⟨b.entry+243,5,[]⟩,
   ⟨b.entry+248,3,[]⟩,
   ⟨b.entry+251,4,[]⟩,
   ⟨b.entry+255,5,[(.write,cell os.profile b 40,8)]⟩,
   ⟨b.entry+260,3,[]⟩]

def extraPrepareLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+413,5,[(.write,cell os.profile b 80,8)]⟩,
   ⟨b.entry+418,3,[]⟩,
   ⟨b.entry+421,3,[]⟩,
   ⟨b.entry+424,5,[]⟩,
   ⟨b.entry+429,3,[]⟩,
   ⟨b.entry+432,4,[]⟩,
   ⟨b.entry+436,5,[(.write,cell os.profile b 48,8)]⟩,
   ⟨b.entry+441,3,[]⟩]

end Quic.FrameAck.X86_64
