import Expected.QuicHandshakeCompleteSites
import Expected.QuicDiscardSpaceLayout

namespace Quic.HandshakeComplete.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load Profile)
variable {pr : Profile} {l : Load pr}

def discardBuffers (p : Buffers) (d : Children l) : DiscardSpace.Registered.Buffers :=
  ⟨(d.load .discard).actualEntry,p.state,p.arg pr,p.childSP pr,
    continuation (d.load .discard),p.extent⟩

/-- Code mapping granted by the executable loader, independent of the
    contents of the request, state, stack and volatile registers. -/
structure DiscardText (p : Buffers) (d : Children l) : Prop where
  valid : ((discardBuffers p d).code pr).Valid
  state : p.ram.Disjoint ((discardBuffers p d).code pr)
  stack : (p.stackRead pr).Disjoint ((discardBuffers p d).code pr)
  separate : (p.code pr).Disjoint ((discardBuffers p d).code pr)

end Quic.HandshakeComplete.Registered
