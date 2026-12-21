import Expected.QuicStreamTellARM64ConnCall

namespace Quic.StreamTell.ARM64
open Arm64
open Quic.Baseline Quic.StreamTell.Registered

def connCode (b : Buffers) : Region :=
  ⟨b.child .connHandle,52⟩

structure ConnImage {os : OS} (a : Invocation os) : Prop where
  valid : (connCode a.b).Valid
  protectedData : ∀ v, (connCode a.b).Contains v → untouched os.profile a.b v
  apart : (a.b.code os.profile).Disjoint (connCode a.b)
  image : ∀ m : Memory,
    (∀ v, (connCode a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → ConnHandle.ARM64.HasImage (a.b.child .connHandle) m

end Quic.StreamTell.ARM64
