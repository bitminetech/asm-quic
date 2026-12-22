import Expected.QuicFrameAckCosts
import Expected.QuicFrameAckRISCV64Total

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000

variable {a : Invocation}

open Quic.RISCV64.WordRAM

open Quic.OnAck.Registered (Batch)
abbrev Trace := List (Observation (Nested RecoveryTrace))

def charge := chargeNested (OnAck.Registered.cost Quic.OnAck.RISCV64.charge)

def budget (z : Recovery a) (x : Packet) (d : Batch) (loss : DetectLoss.Expected.Input) :=
  cost charge (plan z x []) + d.budget .linuxRV z.b loss

variable {x : Packet} {d : Batch} {loss : DetectLoss.Expected.Input}

end Quic.FrameAck.RISCV64
