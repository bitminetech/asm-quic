import Expected.QuicOnAckTrim
import Expected.QuicOnAckX86GrowthTrace
import Expected.QuicOnAckX86TidyEnv

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {s : Cpu}

open Quic.RingTidy.X86_64 (TraceEvent Fetched)
abbrev TidyLog := List Quic.RingTidy.X86_64.TraceEvent

def tidyReturn (base ret : Address) (es : TidyLog) (s t : Cpu) :=
  Fetched base es s t ∧ t.rip = ret ∧ ∀ e ∈ es, e.1 ≠ ret

def tidyRaw (base ret : Address) (s t : Cpu) :=
  ∃ es, tidyReturn base ret es s t

end Quic.OnAck.X86_64
