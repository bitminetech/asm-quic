import Expected.QuicStreamAckedSites
import Expected.QuicStreamAdvanceModel

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)

variable {pr : Profile} {l : Load pr}

def moveSite (b : Bool) : Site := if b then .drain else .advance

def moveLayout (p : Buffers) (pr : Profile) (b : Bool) : StreamAdvance.Registered.Buffers :=
  let k := moveSite b
  ⟨p.entry + BitVec.ofNat 64 (k.target pr),
    p.entry + ((StreamAdvance.Registered.linkMap pr).heapEntry - (linkMap pr).entry),
    p.state,p.offsetPtr pr,p.childSP pr,p.entry + BitVec.ofNat 64 (k.resume pr),p.extent⟩

def protectedCode (p : Buffers) (pr : Profile) (r : Region) : Prop :=
  r.Valid ∧ p.ram.Disjoint r ∧ (p.stackRead pr).Disjoint r ∧ (p.code pr).Disjoint r

/-- Deployment grants for the three code regions reached by stream advancement.
    Stack and argument regions are established by the wrapper proof. -/
structure Engines (d : Children l) (p : Buffers) where
  heap : Load pr
  remove : Load pr
  releaseLink : StreamAdvance.Registered.releaseLoad (d.load .drain) heap
  removeLink : StreamAdvance.Registered.removeLoad (d.load .drain) remove
  images : ∀ b, let c := moveLayout p pr b
    protectedCode p pr (c.code pr) ∧ protectedCode p pr (c.callee pr) ∧
    protectedCode p pr (c.removal pr) ∧
    (c.code pr).Disjoint (c.callee pr) ∧ (c.code pr).Disjoint (c.removal pr) ∧
    (c.callee pr).Disjoint (c.removal pr)

end Quic.StreamAcked.Registered
