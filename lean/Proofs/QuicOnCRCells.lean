import Proofs.QuicOnCRJourney
import Proofs.QuicOnCRSpace
import Proofs.QuicStreamFreeView

namespace Quic.OnCR.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)

variable {p : Profile} {b : Buffers} {m : Bytes}

theorem Geometry.lo (_g : Geometry p b) : inside b.input b.request 8 := by
  simp [inside,Buffers.input]

theorem Geometry.upper (g : Geometry p b) : inside b.input (b.request+8) 8 :=
  inside_offset (d := 8) g.input (by change 8+8 ≤ 16; decide) (by decide)

theorem Geometry.upperNat (g : Geometry p b) : (b.request+8).toNat = b.request.toNat+8 :=
  offset_nat (d := 8) (w := 8) g.input (by change 8+8 ≤ 16; decide) (by decide)

theorem Geometry.answerCell (_g : Geometry p b) : inside b.answer b.output 8 := by
  simp [inside,Buffers.answer]

theorem Resources.firstValue (r : Resources b m) :
    wordAt m b.request = BitVec.ofNat 64 b.first :=
  congrArg (BitVec.ofNat 64) r.first

theorem Resources.stopValue (r : Resources b m) (g : Geometry p b) :
    wordAt m (b.request+8) = BitVec.ofNat 64 b.stop := by
  rw [wordAt,g.upperNat,r.stop]

theorem apartWords {r t : Region} {v w : Address} (sep : r.Disjoint t)
    (x : inside r v 8) (y : inside t w 8) :
    v.toNat+8 ≤ w.toNat ∨ w.toNat+8 ≤ v.toNat := by
  unfold inside at x y
  by_cases h : v.toNat ≤ w.toNat
  · by_cases k : v.toNat+8 ≤ w.toNat
    · exact .inl k
    exact (sep w (by unfold Region.Contains;omega) (by unfold Region.Contains;omega)).elim
  · by_cases k : w.toNat+8 ≤ v.toNat
    · exact .inr k
    exact (sep v (by unfold Region.Contains;omega) (by unfold Region.Contains;omega)).elim

end Quic.OnCR.Registered
