import Expected.QuicFrameAckX86ABI
import Expected.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def restoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+771,7,[]⟩,
   ⟨b.entry+778,2,[(.read,cell p b 168,8)]⟩,
   ⟨b.entry+780,2,[(.read,cell p b 176,8)]⟩,
   ⟨b.entry+782,2,[(.read,cell p b 184,8)]⟩,
   ⟨b.entry+784,2,[(.read,cell p b 192,8)]⟩,
   ⟨b.entry+786,1,[(.read,cell p b 200,8)]⟩,
   ⟨b.entry+787,1,[(.read,cell p b 208,8)]⟩,
   ⟨b.entry+788,1,[(.read,b.sp,8)]⟩]

end Quic.FrameAck.X86_64
