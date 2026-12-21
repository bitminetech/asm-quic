import Proofs.QuicFramesOutRecordArea

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)
open Quic.StreamDropRx (readLE_succ readLE_bound)

structure RecordData (b : Buffers) (m : Bytes) (count : UInt64) : Prop where
  used : wordAt m (b.packet+48) = count.toBitVec
  space : count.toNat < AddRef.capacity

variable {p : Profile} {b : Buffers} {m t : Bytes} {count : UInt64}
    {slots : List (Nat × Address)}

theorem RecordData.live (data : RecordData b m count) (g : Geometry p b)
    (bank : Installed p b m t slots) : RecordData b t count := by
  exact ⟨(sameWord g.record g.usedRange (fun _ => bank.record g)).trans data.used,
    data.space⟩

end Quic.FramesOut.Registered
