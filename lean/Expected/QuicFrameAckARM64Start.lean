import Expected.QuicFrameAckARM64Engine
import Expected.QuicStreamFreeNested

namespace Quic.FrameAck.ARM64
open Quic.Baseline
open Arm64
open Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 19200
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def firstEvent (b : Buffers) : Event := ⟨b.entry,4,[(.write,b.sp - 224,16)]⟩

end Quic.FrameAck.ARM64
