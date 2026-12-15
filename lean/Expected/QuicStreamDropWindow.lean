import Expected.QuicStreamDropCall

namespace Quic.StreamDrop.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

/-- At load time the receiver branch and first instruction on return must
    lie within the outer linked image. The receiver checks these again from
    the memory that actually reaches its entry. -/
def Window {profile : Profile} (p : Buffers) (l : Load profile)
    (read : Address → BitVec 8) : Prop :=
  let q := receiveBuffers profile p
  l.linkedEntry = (RX.linkMap profile).entry ∧
  ∃ edge ∈ (RX.linkMap profile).incoming,
    let r : Region := ⟨l.actualCall, (edge.call ++ edge.next).length⟩
    l.linkedCall = edge.site ∧ r.Valid ∧
    p.stateRegion.Disjoint r ∧ (q.stackRead profile).Disjoint r ∧
    (∀ i < r.size, (p.code profile).Contains (l.actualCall + BitVec.ofNat 64 i)) ∧
    readsImage read l.actualCall (edge.call ++ edge.next)

structure Dispatch {profile : Profile} (l : Load profile) (p : Buffers)
    (links : Links profile) (read : Address → BitVec 8) : Prop where
  resolved : Resolved l p links
  room : Room profile p
  window : Window p links.receiver read

end Quic.StreamDrop.Registered
