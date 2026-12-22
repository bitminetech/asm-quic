import Expected.QuicFrameAckX86Stage

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def firstStatusLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+300,5,[(.read,cell os.profile b 64,8)]⟩,
   ⟨b.entry+305,5,[(.read,cell os.profile b 72,8)]⟩,
   ⟨b.entry+310,3,[]⟩,
   ⟨b.entry+313,2,[]⟩]

def firstPointerLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+334,3,[]⟩,
   ⟨b.entry+337,6,[]⟩]

def extraStatusLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+481,3,[]⟩,
   ⟨b.entry+484,2,[]⟩]

def extraPointerLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+500,3,[]⟩,
   ⟨b.entry+503,6,[]⟩]

end Quic.FrameAck.X86_64
