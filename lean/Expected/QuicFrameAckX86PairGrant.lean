import Expected.QuicFrameAckPairImages
import Expected.QuicFrameAckX86SingleGrant
import Expected.QuicFrameAckX86SpaceRun
import Expected.QuicV2X86_64Baseline

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def pairOS : OS → Vget.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

structure PairGrant (l : Load os.profile) (a : Invocation os) : Prop where
  images : PairCall.Images l a.b a.executable a.initial.mem.read V2.X86_64.image Vget.X86_64.bytes
  canon : V2.X86_64.Canon (a.b.child .pair) 219

end Quic.FrameAck.X86_64
