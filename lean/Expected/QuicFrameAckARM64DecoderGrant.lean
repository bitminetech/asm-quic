import Expected.QuicFrameAckARM64Setup
import Expected.QuicFrameAckDecoderResult
import Expected.QuicV3ARM64

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.TPRead.Registered (readsImage)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {os : OS} {a : Invocation os}

structure DecoderLease (a : Invocation os) : Prop where
  code : TripleCode os.profile a.b
  text : readsImage a.initial.mem.read8 (a.b.child .triple) (V3.Linked.text os.profile)
  image : ∀ m : Memory,
    (∀ v, (tripleCode os.profile a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → V3.ARM64.HasImage (a.b.child .triple) m

def decoderOS : OS → V3.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

theorem decoderOS_eq (os : OS) : os.profile = (decoderOS os).profile := by cases os <;> rfl

end Quic.FrameAck.ARM64
