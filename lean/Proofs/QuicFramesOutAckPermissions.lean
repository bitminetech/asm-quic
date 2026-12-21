import Proofs.QuicFramesOutAckLink

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}


variable {r v : Address}

theorem Geometry.ackWrites (g : Geometry p b)
    (hit : AckFrame.Registered.writes p (ackBuffers p b r) v n) : writes p b v n := by
  rcases hit with out|wire|scratch
  · exact .inr (.inr (.inr (.inr (subinside g.ackOut out))))
  · exact .inr (.inr (.inl wire))
  · exact .inr (.inr (.inr (.inr (subinside (g.ackScratch r) scratch))))

theorem Geometry.ackReads (g : Geometry p b)
    (hit : AckFrame.Registered.reads p (ackBuffers p b r) v n) :
    reads p b v n ∨ inside b.wire v n := by
  rcases hit with sp|request|wire|stk
  · exact .inl (.inl (subinside g.spaceRange sp))
  · exact .inl (.inr (.inr (.inr (subinside (Geometry.scratchStack p b) (subinside g.ackIn request)))))
  · exact .inr wire
  · exact .inl (.inr (.inr (.inr (subinside (Geometry.scratchStack p b)
      (subinside (g.ackStack r) stk)))))

theorem Geometry.ackWritable (g : Geometry p b)
    (hit : AckFrame.Registered.Writable p (ackBuffers p b r) v) : Writable p b v := by
  rcases hit with out|wire|scratch
  · exact .inr (.inr (.inr (.inr (submem g.ackOut out))))
  · exact .inr (.inr (.inl wire))
  · exact .inr (.inr (.inr (.inr (submem (g.ackScratch r) scratch))))

theorem Geometry.ackReadable (g : Geometry p b)
    (hit : AckFrame.Registered.Readable p (ackBuffers p b r) v) :
    Readable p b v ∨ b.wire.Contains v := by
  rcases hit with sp|request|wire|stk
  · exact .inl (.inl (submem g.spaceRange sp))
  · exact .inl (.inr (.inr (.inr (submem (Geometry.scratchStack p b) (submem g.ackIn request)))))
  · exact .inr wire
  · exact .inl (.inr (.inr (.inr (submem (Geometry.scratchStack p b)
      (submem (g.ackStack r) stk)))))

theorem Geometry.ackClean (g : Geometry p b) (r : Address) (safe : untouched p b v) :
    AckFrame.Registered.untouched p (ackBuffers p b r) v :=
  ⟨fun h => safe.2.2.2.2 (submem g.ackOut h),safe.2.2.1,
    fun h => safe.2.2.2.2 (submem (g.ackScratch r) h)⟩

theorem Geometry.ackInputFixed (g : Geometry p b) (r : Address)
    (input : (ackBuffers p b r).input.Contains v) :
    ¬ AckFrame.Registered.Writable p (ackBuffers p b r) v := by
  rintro (out|wire|stk)
  · exact g.ackInOut r _ input out
  · exact g.wireStack _ wire (submem (Geometry.scratchStack p b) (submem g.ackIn input))
  · exact g.ackLower (i := 0) (n := 24) (by decide) r _ input
      (show ((ackBuffers p b r).stack p).Contains v from ⟨stk.1,
        Nat.lt_of_lt_of_le stk.2 (Nat.add_le_add_left (Nat.le_add_right _ p.stack) _)⟩)

end Quic.FramesOut.Registered
