import Expected.QuicFrameAckRISCV64FirstParsed
import Expected.QuicFrameAckRISCV64ThroughDelay

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {a : Invocation}

open Quic.RISCV64.WordRAM

def throughFirstLog (a : Invocation) (x : Packet) (delay : Nat) (suffix : Wire) (rest : Children RAMMachine) :=
  scaledLog a x delay (singleChildren a rest) ++
    firstParsedLog a rest (a.b.packet + BitVec.ofNat 64 (x.first + (x.wire.length-suffix.length))) suffix

end Quic.FrameAck.RISCV64
