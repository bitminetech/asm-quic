import Expected.QuicStreamTellX86ConnCall

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered

def connCode (b : Buffers) : Region :=
  ⟨b.child .connHandle,40⟩

structure ConnImage {os : OS} (a : Invocation os) : Prop where
  valid : (connCode a.b).Valid
  protectedData : ∀ v, (connCode a.b).Contains v → untouched os.profile a.b v
  apart : (a.b.code os.profile).Disjoint (connCode a.b)
  executable : ∀ v, (connCode a.b).Contains v → a.executable v ∧ canonical v = true
  image : ∀ m : Mem,
    (∀ v, (connCode a.b).Contains v → m.read v = a.initial.mem.read v) →
    ConnHandle.X86_64.memoryImage (a.b.child .connHandle) m = ConnHandle.Registered.image os.profile

end Quic.StreamTell.X86_64
