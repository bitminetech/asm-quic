import Expected.QuicOnAckARM64GrowthTrace
import Expected.QuicOnAckARM64TidyEnv
import Expected.QuicOnAckTrim

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {s : Arm64.State}

open Arm64
open Quic.RingTidy.ARM64 (TraceEvent Fetched program)
abbrev TidyLog := List Quic.RingTidy.ARM64.TraceEvent

def tidyReturn (base ret : Address) (es : TidyLog) (s t : Arm64.State) :=
  Fetched (Quic.RingTidy.ARM64.program base) es s t ∧ t.pc = ret ∧ ∀ e ∈ es, e.1 ≠ ret

def tidyRaw (base ret : Address) (s t : Arm64.State) :=
  ∃ es, tidyReturn base ret es s t

end Quic.OnAck.ARM64
