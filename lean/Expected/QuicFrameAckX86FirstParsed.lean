import Expected.QuicFrameAckX86Advance

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def firstParsedLog (a : Invocation os) (rest : Children Cpu) (cur : Address) (wire : Wire) :=
  firstReadLog a rest cur wire ++
    ((match Quic.FrameAck.decode wire with
      | none => firstEmptyLog os a.b
      | some _ => firstAdvanceLog os a.b) ++ firstPointerLog os a.b).map Observation.step

end Quic.FrameAck.X86_64
