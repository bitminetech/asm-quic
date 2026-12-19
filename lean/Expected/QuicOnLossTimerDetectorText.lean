import Expected.QuicOnLossTimerDetectorData
import Expected.QuicDetectLossKids

namespace Quic.OnLossTimer.Registered
open Quic.Put24.Contract (Profile)

/-- The linked detector needs read-only text outside the caller's writable grant.
    Its return is in the handler's own code region. -/
structure DetectorText (pr : Profile) (b : Buffers) : Prop where
  valid : ((detector pr b).code pr).Valid
  state : b.arena.Disjoint ((detector pr b).code pr)
  stack : (b.stack pr).Disjoint ((detector pr b).code pr)
  caller : (b.code pr).Disjoint ((detector pr b).code pr)

end Quic.OnLossTimer.Registered
