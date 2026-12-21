import Expected.QuicStreamTellActionSpan
import Expected.QuicStreamTellX86ActionCall

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Action.Registered (imageX86)

structure ActionImage {os : OS} (a : Invocation os) : Prop where
  span : ActionSpan os.profile a.b imageX86
  image : ∀ i < imageX86.length,
    let v := Action.Registered.address (a.b.child .action) i
    a.initial.mem.read v = imageX86[i]!.toBitVec ∧ a.executable v ∧ canonical v = true

end Quic.StreamTell.X86_64
