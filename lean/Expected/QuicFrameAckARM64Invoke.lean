import Expected.QuicFrameAckARM64SaveFrame
import Expected.QuicFrameAckDecoderLink

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

def callOffset : Call → Nat
  | .header => 80
  | .choose => 116
  | .first => 256
  | .extra => 404
  | .ecn => 532
  | .recover => 580

def resume (b : Buffers) (j : Call) := b.entry + BitVec.ofNat 64 (callOffset j + 4)

def callEvent (b : Buffers) (j : Call) : Event :=
  ⟨b.entry + BitVec.ofNat 64 (callOffset j),4,[]⟩

end Quic.FrameAck.ARM64
