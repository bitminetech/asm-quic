import Expected.QuicStreamTellX86StreamCall

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered

open Quic.Put24.Contract (Load)

def streamCode (b : Buffers) : Region := ⟨b.child .streamHandle,48⟩
def innerCode {os : OS} (inner : Load os.profile) : Region := ⟨inner.actualEntry,57⟩

structure StreamImage {os : OS} (a : Invocation os) (inner : Load os.profile) : Prop where
  link : InnerLink inner a.calls
  valid : (streamCode a.b).Valid
  nested : (innerCode inner).Valid
  fixed : ∀ v, (streamCode a.b).Contains v ∨ (innerCode inner).Contains v → untouched os.profile a.b v
  exec : ∀ v, (streamCode a.b).Contains v ∨ (innerCode inner).Contains v → a.executable v ∧ canonical v = true
  image : ∀ m : Mem,
    (∀ v, (streamCode a.b).Contains v ∨ (innerCode inner).Contains v →
      m.read v = a.initial.mem.read v) →
    StreamHandle.X86_64.code (a.b.child .streamHandle) m = StreamHandle.X86_64.wrapperImage ∧
    Handle.X86_64.memoryImage inner.actualEntry m = StreamHandle.Linked.calleeImage os.profile

end Quic.StreamTell.X86_64
