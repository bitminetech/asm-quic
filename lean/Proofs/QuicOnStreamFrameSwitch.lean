import Proofs.QuicOnStreamFrameBridge

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)

variable {p : Profile}

theorem segmentSwitch {S : Type} {cpu : SegmentAdd.Registered.Engine S} {d : SegmentAdd.Registered.Buffers}
    {c f : SegmentAdd.Registered.Children S} {s t : S} (run : c.run = f.run) (h : SegmentAdd.Registered.First cpu p d c s t) :
    SegmentAdd.Registered.First cpu p d f s t := by
  induction h with
  | done ret => exact .done ret
  | more live step _ ih =>
    refine .more live ?_ ih
    cases step with
    | one pc selected fetched => exact .one pc selected fetched
    | child k pc path => exact .child k pc (by rw [← run]; exact path)

end Quic.OnStreamFrame.Registered
