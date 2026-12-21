import Expected.QuicConnTellX86LookupCall

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered

def lookupCode (b : Buffers) : Region :=
  ⟨b.child .streamAt,24⟩

structure LookupImage {os : OS} (a : Invocation os) : Prop where
  valid : (lookupCode a.b).Valid
  protectedData : ∀ v, (lookupCode a.b).Contains v → untouched os.profile a.b v
  apart : (a.b.code os.profile).Disjoint (lookupCode a.b)
  executable : ∀ v, (lookupCode a.b).Contains v → a.executable v ∧ canonical v = true
  image : ∀ m : Mem,
    (∀ v, (lookupCode a.b).Contains v → m.read v = a.initial.mem.read v) →
    StreamAt.X86_64.memoryImage (a.b.child .streamAt) m = StreamAt.Registered.image os.profile

end Quic.ConnTell.X86_64
