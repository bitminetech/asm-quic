import Expected.QuicStreamTellActionSpan
import Expected.QuicStreamTellARM64ActionCall

namespace Quic.StreamTell.ARM64
open Arm64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Action.Registered (imageArm)

structure ActionImage {os : OS} (a : Invocation os) : Prop where
  span : ActionSpan os.profile a.b imageArm
  image : ∀ m : Memory,
    (∀ v, (actionCode a.b imageArm).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → Action.ARM64.HasImage (a.b.child .action) m

end Quic.StreamTell.ARM64
