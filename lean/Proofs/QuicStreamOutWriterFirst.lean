import Expected.QuicStreamOutWriter

namespace Quic.StreamOut.Registered
open Quic.Put24.Contract (Profile Load)

variable {S : Type} {p : Profile} {b : Buffers} {layout : WriterMap p} {calls : Calls p}
    {q q' : State} {job job' : Transfer}
    {cpu : StreamFrame.Registered.Engine S} {s t : S}
    {c c' : StreamFrame.Registered.Children S}

/-- The writer's stopping rule, instruction addresses and child selection
    depend only on the layout. The raw execution can be reindexed without
    assuming anything about the supplied transfer. -/
theorem reindexWriter
    (runs : ∀ k x y, c.run k x y → c'.run k x y)
    (h : StreamFrame.Registered.First cpu p (writer b calls layout q job) c s t) :
    StreamFrame.Registered.First cpu p (writer b calls layout q' job') c' s t := by
  induction h with
  | done ret => exact .done ret
  | more before step _ ih =>
    refine .more before ?_ ih
    cases step with
    | one current selected fetched => exact .one current selected fetched
    | child k present entry run => exact .child k present entry (runs k _ _ run)

end Quic.StreamOut.Registered
