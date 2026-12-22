import Expected.QuicFrameAckX86HeaderCheck
import Expected.QuicFrameAckX86Truncated

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

variable {os : OS} {a : Invocation os}

def checkedLog (a : Invocation os) (x : Packet) (rest : Children Cpu) :=
  headerLog a x rest ++ (headerCheck a.b).map Observation.step

def shortLog (a : Invocation os) (x : Packet) (rest : Children Cpu) :=
  checkedLog a x rest ++ (truncLog a.b ++ (resultLog os a.b ++ restoreLog os.profile a.b)).map Observation.step

end Quic.FrameAck.X86_64
