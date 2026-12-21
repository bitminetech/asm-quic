import Proofs.QuicStreamTellStack
import Expected.QuicStreamTellRegions

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (subvalid)
open Quic.HeapAlloc.Registered (offset_in)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

theorem untouched.notWritable (h : untouched p b v) : ¬ Writable p b v := by
  rintro (hit|hit|hit|hit)
  · exact h.1 hit
  · exact h.2.1 hit
  · exact h.2.2.1 hit
  · exact h.2.2.2 hit

theorem Geometry.writeValid (g : Geometry p b) (ok : writes p b v n) :
    v.toNat + n ≤ 2^64 := by
  rcases ok with hit|hit|hit|hit
  · exact subvalid g.state hit
  · exact subvalid g.list hit
  · exact subvalid g.output hit
  · exact subvalid g.scratch hit

theorem Geometry.writeByte (g : Geometry p b) (ok : writes p b v n) {i : Nat} (hi : i < n) :
    Writable p b (v + BitVec.ofNat 64 i) := by
  rcases ok with hit|hit|hit|hit
  · exact .inl (offset_in g.state hit hi)
  · exact .inr (.inl (offset_in g.list hit hi))
  · exact .inr (.inr (.inl (offset_in g.output hit hi)))
  · exact .inr (.inr (.inr (offset_in g.scratch hit hi)))

end Quic.StreamTell.Registered
