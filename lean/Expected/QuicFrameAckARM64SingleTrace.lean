import Expected.QuicFrameAckARM64Invoke
import Expected.QuicFrameAckARM64Setup
import Expected.QuicFrameAckARM64Varint
import Expected.QuicFrameAckDecoderResult
import Expected.QuicFrameAckSingleBinding

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Profile)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open Quic.Vget (relativeAddress)
open Quic.TPRead.Registered (count)
open Arm64
variable {wire : Wire}

def varintLog (p : Profile) (b : Buffers) (wire : Wire) : List Quic.Vget.TraceEvent :=
  let base := b.child .single
  let pure (off : Nat) : Quic.Vget.TraceEvent := (relativeAddress base off, none, none)
  Quic.Vget.path base (b.slot p) (arg p b 8) (arg p b 16) (count wire) (Quic.TPRead.width wire)
    0 [4] 8 [12, 16, 20, 24, 28] [pure 80, pure 84]
    32 [36, 40] ([44, 48], []) 52 [56, 60, 64] 68 [pure 72, pure 76]

end Quic.FrameAck.ARM64
