import Expected.QuicFrameAckARM64SingleGrant
import Expected.QuicFrameAckARM64SpaceRun
import Expected.QuicFrameAckPairImages
import Expected.QuicV2ARM64Baseline

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load)
open Quic.Vget (relativeAddress)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def pairOS : OS → Vget.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

structure PairGrant (l : Load os.profile) (a : Invocation os) : Prop where
  images : PairCall.Images l a.b (fun v => a.initial.mem.canExec v 1 = true) a.initial.mem.read8
    V2.ARM64.imageBytes Vget.ARM64.imageBytes
  instructions : ∀ i : Fin V2.ARM64.words.length,
    let v := relativeAddress (a.b.child .pair) (4*i.val)
    v.toNat%4 = 0 ∧ a.initial.mem.canExec v 4 = true ∧
      a.initial.mem.read32 v = V2.ARM64.words[i.val]

end Quic.FrameAck.ARM64
