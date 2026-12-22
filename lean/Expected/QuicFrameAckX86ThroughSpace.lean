import Expected.QuicFrameAckSpaceChoice
import Expected.QuicFrameAckX86BeforeSpace
import Expected.QuicFrameAckX86HeaderCases

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

variable {os : OS} {a : Invocation os}

def selectedLog (a : Invocation os) (x : Packet) (rest : Children Cpu) :
    List (Observation (decoderChildren a (spaceChildren a rest)).Log) :=
  checkedLog a x (spaceChildren a rest) ++
    ((beforeSpaceLog os a.b).map Observation.step ++
      [.step (callEvent os.profile a.b .choose),
       .nested .space (.inr (.inl (pnTrace os.profile a.b (selectSpace x.q))))])

end Quic.FrameAck.X86_64
