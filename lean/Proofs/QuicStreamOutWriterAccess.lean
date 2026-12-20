import Proofs.QuicStreamOutWriterInputs

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset offset_in)
open Quic.StreamFree.Registered (submem subvalid subinside)

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p} {layout : WriterMap p}
    {s : State} {job : Transfer} {v : Address} {n : Nat}

namespace Geometry

variable (g : Geometry p b)
include g

theorem writerReads (h : StreamFrame.Registered.reads p (writer b calls layout s job) v n) :
    reads p b v n := by
  rcases h with hit|hit|hit|hit|hit
  · exact .inl hit
  · exact .inl (subinside g.streamRange hit)
  · exact .inr (.inr (.inr (subinside (g.localInside (off := 0) (n := 64)
      (by decide) (by decide)) hit)))
  · exact .inr (.inr (.inl hit))
  · exact .inr (.inr (.inr (subinside (g.writerInside (calls := calls)
      (layout := layout) (s := s) (job := job)) hit)))

theorem writerReadable (h : StreamFrame.Registered.Readable p (writer b calls layout s job) v) :
    Readable p b v := by
  rcases h with hit|hit|hit|hit|hit
  · exact .inl hit
  · exact .inl (submem g.streamRange hit)
  · exact .inr (.inr (.inr (submem (g.localInside (off := 0) (n := 64)
      (by decide) (by decide)) hit)))
  · exact .inr (.inr (.inl hit))
  · exact .inr (.inr (.inr (submem (g.writerInside (calls := calls)
      (layout := layout) (s := s) (job := job)) hit)))

theorem writerCounts : inside (b.scratch p) (localPtr p b 64) 16 :=
  g.frameWord (off := bodyStart p+64) (by cases p <;> decide) (by decide)

theorem writerScratch :
    let r := (writer b calls layout s job).scratch p
    inside (b.scratch p) r.base r.size :=
  subinside (g.writerStack (calls := calls) (layout := layout) (s := s) (job := job)).1
    (StreamFrame.Registered.Geometry.scratchStack p _)

theorem writerWrites (room : s.wire.length ≤ b.q.room) (pos : 0 < n)
    (h : StreamFrame.Registered.writes p (writer b calls layout s job) v n) :
    writes p b v n := by
  rcases h with hit|hit|hit|hit
  · exact .inr (.inl hit)
  · let w := (writer b calls layout s job).wire
    have large : 0 < w.size := by
      change inside w v n at hit
      unfold inside at hit
      omega
    have fit : b.q.skip+s.wire.length-(b.q.skip+s.wire.length)%8 + w.size ≤ b.wire.size := by
      change _ + ((b.q.skip+s.wire.length)%8 + (b.q.room-s.wire.length)) ≤ b.q.skip+b.q.room
      omega
    have span : inside b.wire w.base w.size := inside_offset g.wire fit large
    exact .inr (.inr (.inl (subinside span hit)))
  · exact .inr (.inr (.inr (.inr (subinside g.writerCounts hit))))
  · exact .inr (.inr (.inr (.inr (subinside (g.writerScratch (calls := calls)
      (layout := layout) (s := s) (job := job)) hit))))

theorem writerWritable (room : s.wire.length ≤ b.q.room)
    (h : StreamFrame.Registered.Writable p (writer b calls layout s job) v) :
    Writable p b v := by
  rcases h with hit|hit|hit|hit
  · exact .inr (.inl hit)
  · exact .inr (.inr (.inl ((g.writerWire (calls := calls) (layout := layout) (job := job) room).2 v hit)))
  · exact .inr (.inr (.inr (.inr (submem g.writerCounts hit))))
  · exact .inr (.inr (.inr (.inr (submem (g.writerScratch (calls := calls)
      (layout := layout) (s := s) (job := job)) hit))))

end Geometry
end Quic.StreamOut.Registered
