import Expected.QuicFrameAckRISCV64DecoderRun
import Expected.QuicFrameAckRISCV64Invoke

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

variable {a : Invocation}

def headerLog (a : Invocation) (x : Packet) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a rest).Log) :=
  (.step (observe a.b.entry 0 a.initial) ::
    (initLog a.b).map Observation.step) ++
    ((setupLog a.b).map Observation.step ++ [.step (callEvent a.b .header),
      .nested .triple (.inl (decoderTrace a .header x.first x.wire))])

end Quic.FrameAck.RISCV64
