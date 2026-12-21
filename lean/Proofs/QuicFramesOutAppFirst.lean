import Expected.QuicFramesOutAppLayout
import Expected.QuicStreamOutExecution

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

variable {S : Type} {p : Profile} {s t : S}

theorem reindexApplication {cpu : AppFrames.Registered.Engine S}
    {c c' : AppFrames.Registered.Children S}
    {left right : AppFrames.Registered.Buffers}
    (entry : left.entry = right.entry) (ret : left.ret = right.ret) (child : left.child = right.child)
    (runs : ∀ k x y, c.run k x y → c'.run k x y)
    (h : AppFrames.Registered.First cpu p left c s t) :
    AppFrames.Registered.First cpu p right c' s t := by
  induction h with
  | done before => exact .done (before.trans (congrArg some ret))
  | more before step _ ih =>
    refine .more (by rw [← ret];exact before) ?_ ih
    cases step with
    | one current selected fetched =>
      refine .one current ?_ ?_
      · rw [AppFrames.Registered.Buffers.code,← entry];exact selected
      · rw [← entry];exact fetched
    | child k present atPC run =>
      exact .child k present (by rw [← child];exact atPC) (runs k _ _ run)

theorem reindexStream {cpu : StreamOut.Registered.Engine S}
    {c c' : StreamOut.Registered.Children S}
    {left right : StreamOut.Registered.Buffers}
    (entry : left.entry = right.entry) (ret : left.ret = right.ret) (child : left.child = right.child)
    (runs : ∀ k x y, c.run k x y → c'.run k x y)
    (h : StreamOut.Registered.First cpu p left c s t) :
    StreamOut.Registered.First cpu p right c' s t := by
  induction h with
  | done before => exact .done (before.trans (congrArg some ret))
  | more before step _ ih =>
    refine .more (by rw [← ret];exact before) ?_ ih
    cases step with
    | one current selected fetched =>
      refine .one current ?_ ?_
      · rw [StreamOut.Registered.Buffers.code,← entry];exact selected
      · rw [← entry];exact fetched
    | child k present atPC run =>
      exact .child k present (by rw [← child];exact atPC) (runs k _ _ run)

end Quic.FramesOut.Registered
