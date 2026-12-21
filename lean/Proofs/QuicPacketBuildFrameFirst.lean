import Expected.QuicFramesOutExecution
import Expected.QuicAckFrameExecution

namespace Quic.PacketBuild.Registered
open Quic.Put24.Contract (Profile)

variable {S : Type} {s t : S} {p : Profile}

theorem framesFirst {cpu : FramesOut.Registered.Engine S}
    {b : FramesOut.Registered.Buffers} {c d : FramesOut.Registered.Children S}
    (runs : ∀ k x y, c.run k x y → d.run k x y)
    (h : FramesOut.Registered.First cpu p b c s t) :
    FramesOut.Registered.First cpu p b d s t := by
  induction h with
  | done ret => exact .done ret
  | more before step _ ih =>
    refine .more before ?_ ih
    cases step with
    | one current selected fetched => exact .one current selected fetched
    | child k present atPC run => exact .child k present atPC (runs _ _ _ run)

theorem ackFirst {cpu : AckFrame.Registered.Engine S}
    {b : AckFrame.Registered.Buffers} {c d : AckFrame.Registered.Children S}
    (runs : ∀ k x y, c.run k x y → d.run k x y)
    (h : AckFrame.Registered.First cpu p b c s t) :
    AckFrame.Registered.First cpu p b d s t := by
  induction h with
  | done ret => exact .done ret
  | more before step _ ih =>
    refine .more before ?_ ih
    cases step with
    | one current selected fetched => exact .one current selected fetched
    | child k atPC run => exact .child k atPC (runs _ _ _ run)

end Quic.PacketBuild.Registered
