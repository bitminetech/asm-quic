import Expected.QuicStreamResetLocalContract

namespace Quic.StreamResetLocal.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

/-- The actual drop call, continuation and argument setup are all part
    of the wrapper image. Include the callee's stack separation checks. -/
def Site {profile : Profile} (p : Buffers) (l : Load profile) (read : Address → BitVec 8) : Prop :=
  l.linkedEntry = (StreamDrop.Registered.linkMap profile).entry ∧
  ∃ pair ∈ (StreamDrop.Registered.linkMap profile).incoming, l.linkedCall = pair.2.site ∧
    ∀ op ∈ pair.1 ++ [(pair.2.site,pair.2.call ++ pair.2.next)],
      let pc := op.1 + l.slide
      let r : Region := ⟨pc,op.2.length⟩
      r.Valid ∧ ((p.drop profile).stackRead profile).Disjoint r ∧
      ((p.receiver profile).stackRead profile).Disjoint r ∧
      (∀ i < r.size, (p.code profile).Contains (pc + BitVec.ofNat 64 i)) ∧
      readsImage read pc op.2

end Quic.StreamResetLocal.Registered
