import Expected.QuicFrameAckDecoderResult
import Expected.QuicFrameAckRISCV64Invoke
import Expected.QuicFrameAckRISCV64Setup
import Expected.QuicFrameAckRISCV64SingleEntry
import Expected.QuicFrameAckRISCV64Varint
import Expected.QuicFrameAckSingleBinding

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

open Quic.Vget (relativeAddress)
open Quic.TPRead.Registered (count)
variable {wire : Wire}

open Quic.Vget (TraceEvent)
def varintLog (b : Buffers) (wire : Wire) : List TraceEvent :=
  let base := b.child .single
  let pure (off : Nat) : TraceEvent := (relativeAddress base off, none, none)
  Quic.Vget.path base (b.slot .linuxRV) (arg .linuxRV b 8) (arg .linuxRV b 16) (count wire) (Quic.TPRead.width wire)
    0 [2] 4 [8, 12, 14, 18] [pure 56, pure 58]
    22 [24] ([28], [32]) 36 [40, 42, 46, 48] 50 [pure 52, pure 54]

end Quic.FrameAck.RISCV64
