import Proofs.QuicFramesOutMark

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (wordAt wordWritten submem)

variable {p : Profile} {b : Buffers} {m s t : Bytes} {flags : UInt64}
    {slots : List (Nat × Address)}

theorem Installed.marked (bank : Installed p b m s slots) (g : Geometry p b)
    (write : Marked b flags s t)
    (store : t = Quic.StreamFree.Registered.written s (b.packet+40) (Elicit.mark flags.toBitVec)) :
    ∃ u, Marked b flags m u ∧ wordAt u (b.packet+40) = Elicit.mark flags.toBitVec ∧
      Installed p b u t slots := by
  obtain ⟨u,keep,installed,same⟩ := bank.packet g write.recordOnly
  refine ⟨u,⟨keep,?_,?_⟩,?_,installed⟩
  · intro i hi
    exact (congrArg UInt8.toBitVec (same _ (offset_in g.record g.packetFlagsRange hi))).trans
      (write.flagsWord i hi)
  · intro v hv
    by_cases hit : b.record.Contains v
    · exact (same v hit).trans ((write.other v hv).trans (bank.record g hit))
    · exact keep v hit
  · refine (sameWord g.record g.packetFlagsRange same).trans ?_
    rw [store,wordWritten]

end Quic.FramesOut.Registered
