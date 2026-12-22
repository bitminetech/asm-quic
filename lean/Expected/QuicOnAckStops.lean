import Expected.QuicOnAckContract
import Expected.QuicRTTSampleContract

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.RTTSample (TraceEvent)
/-- Stop with the first retirement of the callee's return instruction. -/
def StopsAt (pc : Address) : List TraceEvent → Prop
  | [] => False
  | e::es => if e.1 = pc then es = [] else StopsAt pc es

variable {pc : Address} {e : TraceEvent}

end Quic.OnAck.Registered
