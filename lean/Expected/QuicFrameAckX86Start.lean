import Expected.QuicFrameAckX86Engine
import Expected.QuicStreamFreeNested
import Expected.QuicTPReadRegions
import Expected.QuicTPWriteX86Program
import Expected.QuicV3X86_64State
import Requirements.QuicVgetX86_64

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def firstEvent (b : Buffers) : Event := ⟨b.entry,1,[(.write,b.sp - 8,8)]⟩

end Quic.FrameAck.X86_64
