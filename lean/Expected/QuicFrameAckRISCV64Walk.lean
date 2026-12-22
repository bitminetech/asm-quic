import Expected.QuicFrameAckRISCV64ThroughWidth
import Expected.QuicFrameAckRangesEnd

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {a : Invocation}

open Quic.RISCV64.WordRAM

def rangePlan (a : Invocation) (x : Packet) (rest : Children RAMMachine) :
    RangePlan (Observation (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))).Log) where
  test := (loopGateLog a.b).map Observation.step
  gap := gapLog a x rest
  width i prior gap len := (widthLog a.b i prior gap len).map Observation.step
  fits wire := wire.length ≠ 0 → (pairLog a.b wire).length ≤ 288

end Quic.FrameAck.RISCV64
