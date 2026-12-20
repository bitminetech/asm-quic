import Proofs.QuicStreamOutStack
import Expected.QuicStreamOutRegions

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (subvalid)
open Quic.HeapAlloc.Registered (offset_in)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

theorem untouched.notWritable (h : untouched p b v) : ¬ Writable p b v := by
  rintro (⟨r,mem,live⟩|hit|hit|hit|hit)
  · exact h.1 r mem live
  · exact h.2.1 hit
  · exact h.2.2.1 hit
  · exact h.2.2.2.1 hit
  · exact h.2.2.2.2 hit

theorem Geometry.writeValid (g : Geometry p b) (ok : writes p b v n) :
    v.toNat + n ≤ 2^64 := by
  rcases ok with ⟨r,mem,hit⟩|hit|hit|hit|hit
  · exact subvalid (subvalid g.state (g.changedInside mem)) hit
  · exact subvalid g.record hit
  · exact subvalid g.wire hit
  · exact subvalid g.counts hit
  · exact subvalid g.scratch hit

theorem Geometry.writeByte (g : Geometry p b) (ok : writes p b v n) {i : Nat} (hi : i < n) :
    Writable p b (v + BitVec.ofNat 64 i) := by
  rcases ok with ⟨r,mem,hit⟩|hit|hit|hit|hit
  · exact .inl ⟨r,mem,offset_in (subvalid g.state (g.changedInside mem)) hit hi⟩
  · exact .inr (.inl (offset_in g.record hit hi))
  · exact .inr (.inr (.inl (offset_in g.wire hit hi)))
  · exact .inr (.inr (.inr (.inl (offset_in g.counts hit hi))))
  · exact .inr (.inr (.inr (.inr (offset_in g.scratch hit hi))))

end Quic.StreamOut.Registered
