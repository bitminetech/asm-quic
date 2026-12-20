import Expected.QuicAppFramesWriter
import Expected.QuicStreamFrameExecution

namespace Quic.AppFrames.Registered
open Quic.Put24.Contract (Profile Load)

variable {S : Type} {p : Profile} {b : Buffers} {layout : WriterMap p} {calls : Calls p}
    {q q' : State} {job job' : Stream}
    {cpu : StreamOut.Registered.Engine S} {s t : S}
    {c c' : StreamOut.Registered.Children S}

/-- The writer's stopping rule, instruction addresses and child selection
    depend only on the layout. The raw execution can be reindexed without
    assuming anything about the supplied transfer. -/
theorem reindexWriter
    (runs : ∀ k x y, c.run k x y → c'.run k x y)
    (h : StreamOut.Registered.First cpu p (writer b calls layout q job) c s t) :
    StreamOut.Registered.First cpu p (writer b calls layout q' job') c' s t := by
  induction h with
  | done ret => exact .done ret
  | more before step _ ih =>
    refine .more before ?_ ih
    cases step with
    | one current selected fetched => exact .one current selected fetched
    | child k present entry run => exact .child k present entry (runs k _ _ run)

theorem changeWriterLayout {cpu : StreamFrame.Registered.Engine S}
    {c c' : StreamFrame.Registered.Children S} {left right : StreamFrame.Registered.Buffers}
    (entry : left.entry = right.entry) (ret : left.ret = right.ret) (child : left.child = right.child)
    (runs : ∀ k x y, c.run k x y → c'.run k x y)
    (h : StreamFrame.Registered.First cpu p left c s t) :
    StreamFrame.Registered.First cpu p right c' s t := by
  induction h with
  | done before => exact .done (before.trans (congrArg some ret))
  | more before step _ ih =>
    refine .more (by rw [← ret];exact before) ?_ ih
    cases step with
    | one current selected fetched =>
      refine .one current ?_ ?_
      · rw [StreamFrame.Registered.Buffers.code,← entry];exact selected
      · rw [← entry];exact fetched
    | child k present atPC run =>
      exact .child k present (by rw [← child];exact atPC) (runs k _ _ run)

end Quic.AppFrames.Registered
