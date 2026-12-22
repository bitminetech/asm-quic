import Expected.QuicFrameAckWork
import Expected.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS}

def setupLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+17,3,[]⟩,
   ⟨b.entry+20,3,[]⟩,
   ⟨b.entry+23,3,[(.read,b.request,8)]⟩,
   ⟨b.entry+26,3,[]⟩,
   ⟨b.entry+29,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry+33,4,[(.read,b.request+16,8)]⟩,
   ⟨b.entry+37,4,[(.write,workAt b 96,8)]⟩,
   ⟨b.entry+41,8,[(.write,workAt b 104,8)]⟩,
   ⟨b.entry+49,4,[(.read,b.request+32,8)]⟩,
   ⟨b.entry+53,3,[]⟩,
   ⟨b.entry+56,8,[(.write,cell os.profile b 144,8)]⟩,
   ⟨b.entry+64,8,[(.write,cell os.profile b 152,8)]⟩,
   ⟨b.entry+72,7,[]⟩,
   ⟨b.entry+79,4,[(.write,cell os.profile b 0,8)]⟩,
   ⟨b.entry+83,3,[]⟩,
   ⟨b.entry+86,4,[]⟩,
   ⟨b.entry+90,4,[]⟩]

end Quic.FrameAck.X86_64
