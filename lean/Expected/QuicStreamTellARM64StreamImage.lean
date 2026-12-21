import Expected.QuicStreamTellARM64StreamCall

namespace Quic.StreamTell.ARM64
open Arm64
open Quic.Baseline Quic.StreamTell.Registered

open Quic.Put24.Contract (Load)

def streamCode (b : Buffers) : Region := ⟨b.child .streamHandle,52⟩
def innerCode {os : OS} (inner : Load os.profile) : Region := ⟨inner.actualEntry,80⟩

structure StreamImage {os : OS} (a : Invocation os) (inner : Load os.profile) : Prop where
  link : InnerLink inner a.calls
  valid : (streamCode a.b).Valid
  nested : (innerCode inner).Valid
  fixed : ∀ v, (streamCode a.b).Contains v ∨ (innerCode inner).Contains v → untouched os.profile a.b v
  image : ∀ m : Memory,
    (∀ v, (streamCode a.b).Contains v ∨ (innerCode inner).Contains v →
      m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) →
    StreamHandle.ARM64.HasImage (a.b.child .streamHandle) m ∧
    Handle.ARM64.HasImage inner.actualEntry m

end Quic.StreamTell.ARM64
