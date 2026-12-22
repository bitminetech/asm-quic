import Expected.QuicFrameAckRISCV64BeforeSpace
import Expected.QuicFrameAckRISCV64HeaderCases
import Expected.QuicFrameAckSpaceChoice

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

variable {a : Invocation}

def selectedLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  checkedLog a x (spaceChildren a rest) ++
    ((beforeSpaceLog a.b).map Observation.step ++
      [.step (callEvent a.b .choose),
       .nested .space (.inr (.inl (pnTrace a.b (selectSpace x.q))))])

end Quic.FrameAck.RISCV64
