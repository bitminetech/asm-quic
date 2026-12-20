import Expected.QuicTPReadMachine

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

/-- The two executable regions are supplied by the linked image. Data
    ranges and output separation follow from the reader's frame. -/
structure ComparisonImage (p : Profile) (b : Buffers) (target resume : Address) : Prop where
  primary : (Region.mk (b.child .cid) (CidIs.Registered.textSize p)).Valid
  tail : (Region.mk target (Quic.Equal.Registered.activeBytes p)).Valid
  separate : (Region.mk (b.child .cid) (CidIs.Registered.textSize p)).Disjoint
    ⟨target,Quic.Equal.Registered.activeBytes p⟩
  primaryAway : (b.stack p).Disjoint ⟨b.child .cid,CidIs.Registered.textSize p⟩
  tailAway : (b.stack p).Disjoint ⟨target,Quic.Equal.Registered.activeBytes p⟩
  outside : ¬ (Region.mk (b.child .cid) (CidIs.Registered.textSize p)).Contains resume ∧
    ¬ (Region.mk target (Quic.Equal.Registered.activeBytes p)).Contains resume

end Quic.TPRead.Registered
