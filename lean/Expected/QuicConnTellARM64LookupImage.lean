import Expected.QuicConnTellARM64LookupCall

namespace Quic.ConnTell.ARM64
open Arm64
open Quic.Baseline Quic.ConnTell.Registered

def lookupCode (b : Buffers) : Region :=
  ⟨b.child .streamAt,32⟩

structure LookupImage {os : OS} (a : Invocation os) : Prop where
  valid : (lookupCode a.b).Valid
  protectedData : ∀ v, (lookupCode a.b).Contains v → untouched os.profile a.b v
  apart : (a.b.code os.profile).Disjoint (lookupCode a.b)
  image : ∀ m : Memory,
    (∀ v, (lookupCode a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → StreamAt.ARM64.HasImage (a.b.child .streamAt) m

end Quic.ConnTell.ARM64
