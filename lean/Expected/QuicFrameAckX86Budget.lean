import Expected.QuicFrameAckCosts
import Expected.QuicFrameAckX86Total

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000

variable {os : OS} {a : Invocation os}

open Quic.OnAck.Registered (Batch)
abbrev Trace := List (Observation (Nested RecoveryTrace))

def charge := chargeNested (OnAck.Registered.cost Quic.OnAck.X86_64.charge)

def budget (z : Recovery a) (x : Packet) (d : Batch) (loss : DetectLoss.Expected.Input) :=
  cost charge (plan z x []) + d.budget os.profile z.b loss

variable {x : Packet} {d : Batch} {loss : DetectLoss.Expected.Input}

end Quic.FrameAck.X86_64
