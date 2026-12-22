import Expected.QuicFrameAckDecoderResult
import Expected.QuicFrameAckSingleBinding
import Expected.QuicFrameAckX86Invoke
import Expected.QuicFrameAckX86Setup
import Expected.QuicFrameAckX86Varint

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Profile)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open Quic.Vget (relativeAddress)
open Quic.TPRead.Registered (count)
variable {wire : Wire}

open Quic.Vget (TraceEvent)
def varintLog (p : Profile) (b : Buffers) (wire : Wire) : List TraceEvent :=
  let base := b.child .single
  let atSite := relativeAddress base
  let pure (off : Nat) : TraceEvent := (atSite off, none, none)
  let ret (off : Nat) : TraceEvent := (atSite off, some (childSP p b, 8), none)
  Quic.Vget.path base (b.slot p) (arg p b 8) (arg p b 16) (count wire) (Quic.TPRead.width wire)
    0 [3, 6] 8 [11, 14, 17, 23, 26, 29] [pure 71, ret 76]
    31 [34, 38] ([43, 46], [48]) 52 [56, 59, 62] 64 [pure 68, ret 70]

end Quic.FrameAck.X86_64
