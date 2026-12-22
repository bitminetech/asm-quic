import Expected.QuicOnAckGrowthLink

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.CCAcked (TraceEvent)
/-- Each offset names a return instruction in the linked congestion helper. -/
def ReturnsAt (base : Address) (offsets : List Nat) (pc : Address) : Bool :=
  offsets.contains (pc-base).toNat

def EndsWith (stop : Address → Bool) : List TraceEvent → Prop
  | [] => False
  | e::es => if stop e.1 then es = [] else EndsWith stop es

variable {stop : Address → Bool} {e : TraceEvent}

end Quic.OnAck.Registered
