import Expected.QuicConnTellActionSpan
import Expected.QuicConnTellARM64ActionCall

namespace Quic.ConnTell.ARM64
open Arm64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Action.Registered (imageArm)

structure ActionImage {os : OS} (a : Invocation os) : Prop where
  span : ActionSpan os.profile a.b imageArm
  image : ∀ m : Memory,
    (∀ v, (actionCode a.b imageArm).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → Action.ARM64.HasImage (a.b.child .action) m

end Quic.ConnTell.ARM64
