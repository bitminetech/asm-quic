import Expected.QuicOnAckARM64ABI
import Expected.QuicOnAckARM64Invoke
import Expected.QuicOnAckARM64SpaceCall
import Expected.QuicOnAckARM64TimerEnv
import Expected.QuicOnAckARM64TimerRun
import Expected.QuicOnAckCost
import Expected.QuicOnAckPeerCheck
import Requirements.QuicRd8ARM64

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {a : Invocation os} {s t : Arm64.State}

structure TimerStart (a : Invocation os) (s : Arm64.State) : Prop where
  writes : Framed a s
  pc : s.pc = a.b.child .timer
  link : reg s 30 = resume a.b .timer
  sp : s.sp = childSP os.profile a.b
  running : s.status = .Running
  conn : reg s 0 = a.b.connection
  now : reg s 1 = a.b.clock

end Quic.OnAck.ARM64
