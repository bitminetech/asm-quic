import Proofs.QuicAppFramesWriterGeometry
import Proofs.QuicStreamOutStack

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset offset_in)
open Quic.StreamFree.Registered (submem subvalid subinside)

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p} {layout : WriterMap p}
    {s : State} {job : Stream} {v : Address} {n : Nat}

theorem writerChanges (hx : StreamSlot job ∈ b.slots) {r : Region}
    (mem : r ∈ (writer b calls layout s job).changed) : r ∈ b.changed := by
  change r ∈ b.fields job.source.slot ++ [⟨b.connection+2120,8⟩] at mem
  rw [Buffers.changed,List.mem_append]
  rcases List.mem_append.mp mem with fields|last
  · exact .inr (List.mem_flatMap.mpr ⟨StreamSlot job,hx,fields⟩)
  · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ last))

namespace Geometry

variable (g : Geometry p b)
include g

theorem writerReads (h : StreamOut.Registered.reads p (writer b calls layout s job) v n) :
    reads p b v n := by
  rcases h with hit|hit|hit|hit
  · exact .inl hit
  · exact .inr (.inr (.inr (subinside (g.localInside (off := writerOffset p) (n := 40)
      (by cases p <;> decide) (by decide)) hit)))
  · exact .inr (.inr (.inl hit))
  · exact .inr (.inr (.inr (subinside (g.writerInside (calls := calls)
      (layout := layout) (s := s) (job := job)) hit)))

theorem writerReadable (h : StreamOut.Registered.Readable p (writer b calls layout s job) v) :
    Readable p b v := by
  rcases h with hit|hit|hit|hit
  · exact .inl hit
  · exact .inr (.inr (.inr (submem (g.localInside (off := writerOffset p) (n := 40)
      (by cases p <;> decide) (by decide)) hit)))
  · exact .inr (.inr (.inl hit))
  · exact .inr (.inr (.inr (submem (g.writerInside (calls := calls)
      (layout := layout) (s := s) (job := job)) hit)))

theorem writerCounts : inside (b.scratch p) (localPtr p b (writerOffset p + 40)) 8 :=
  g.frameWord (off := bodyStart p+(writerOffset p+40)) (by cases p <;> decide) (by decide)

theorem writerScratch :
    let r := (writer b calls layout s job).scratch p
    inside (b.scratch p) r.base r.size :=
  subinside (g.writerStack (calls := calls) (layout := layout) (s := s) (job := job)).1
    (StreamOut.Registered.Geometry.scratchStack p _)

theorem writerWrites (hx : StreamSlot job ∈ b.slots) (room : s.wire.length ≤ b.q.room) (pos : 0 < n)
    (h : StreamOut.Registered.writes p (writer b calls layout s job) v n) :
    writes p b v n := by
  rcases h with ⟨r,mem,hit⟩|hit|hit|hit|hit
  · exact .inl ⟨r,writerChanges (calls := calls) (layout := layout) (s := s) hx mem,hit⟩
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

theorem writerWritable (hx : StreamSlot job ∈ b.slots) (room : s.wire.length ≤ b.q.room)
    (h : StreamOut.Registered.Writable p (writer b calls layout s job) v) :
    Writable p b v := by
  rcases h with ⟨r,mem,hit⟩|hit|hit|hit|hit
  · exact .inl ⟨r,writerChanges (calls := calls) (layout := layout) (s := s) hx mem,hit⟩
  · exact .inr (.inl hit)
  · exact .inr (.inr (.inl ((g.writerWire (calls := calls) (layout := layout) (job := job) room).2 v hit)))
  · exact .inr (.inr (.inr (.inr (submem g.writerCounts hit))))
  · exact .inr (.inr (.inr (.inr (submem (g.writerScratch (calls := calls)
      (layout := layout) (s := s) (job := job)) hit))))

end Geometry
end Quic.AppFrames.Registered
