import Expected.QuicOnAckStops
import Expected.QuicRTTSampleRISCV64Baseline
import Init.Data.BitVec.Bitblast

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
open Quic.RTTSample (relativeAddress)
open Quic.RTTSample.RISCV64 (Fetched)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def sampleRet (b : Baseline.Address) := relativeAddress b 180

def sampleRaw (b : Buffers) (s t : RAMMachine) : Prop :=
  ∃ es, StopsAt (sampleRet (b.child .rtt)) es ∧
    Fetched (b.child .rtt) s es t

end Quic.OnAck.RISCV64
