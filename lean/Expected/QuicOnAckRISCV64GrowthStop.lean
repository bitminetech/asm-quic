import Expected.QuicCCAckedRFCRISCV64Baseline
import Expected.QuicOnAckGrowthEnd
import Models.RISCV64Dispatch
import Std.Tactic

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
open Quic.CCAckedRFC.RISCV64 (Fetched)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def growthReturn (b : Baseline.Address) := ReturnsAt b [12,124,132]

def growthRaw (b : Buffers) (s t : RAMMachine) : Prop :=
  ∃ es, EndsWith (growthReturn (b.child .growth)) es ∧
    Fetched (b.child .growth) s es t

end Quic.OnAck.RISCV64
