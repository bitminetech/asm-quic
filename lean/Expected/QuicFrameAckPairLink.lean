import Expected.QuicFrameAckClip
import Expected.QuicV2Baseline

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

namespace PairCall

def site (p : Profile) : Site p := Call.extra.index p
variable {p : Profile} {l : Load p}

def NoWrap (l : Load p) :=
  ∀ a ∈ [(V2.Linked.sites p).entry,(V2.Linked.sites p).leaf] ++
    ((V2.Linked.sites p).incoming ++ (V2.Linked.sites p).nested).flatMap (fun e => [e.site,e.resume]),
    ((a + l.slide).toNat : Int) = a.toNat + l.slide.toInt

end PairCall
end Quic.FrameAck.Registered
