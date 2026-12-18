import Proofs.QuicCertExtsPolicyBuffer

namespace Quic.CertExts.Registered

open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written wordWritten)
open Quic.Put24.Contract (Profile)
open Quic.Baseline

variable {p : Profile} {b : Buffers} {m q u t : Bytes} {r : Result}

theorem policyWrite (g : Geometry p b) (acc : Accumulator p b m r)
    (src : ChangedWithin ((b.stage p).toNat+64) ((b.stage p).toNat+80) m q)
    (cell : ChangedWithin (workStart p b) ((b.stage p).toNat) q u)
    {value : Address} (eq : t = written u (b.slot p 80) value) :
    BelowTable p b m t ∧ Accumulator p b t r ∧ wordAt t (b.slot p 80) = value := by
  have out : ChangedWithin ((b.stage p).toNat+64) ((b.stage p).toNat+88) u t := by
    have := g.stageOffset (off := 80) (by decide)
    rw [eq];exact ChangedWithin.store _ _ (by omega) (by omega)
  have frame : Work p b q u := by intro i ne;have := cell i ne;omega
  refine ⟨?_,((acc.above g src).work g frame).above g out,by rw [eq,wordWritten]⟩
  unfold BelowTable
  refine ChangedWithin.chain (q := q) ?_ (ChangedWithin.chain (q := u) ?_ ?_)
  · intro i ne;have := src i ne;unfold workStart;omega
  · intro i ne;have := cell i ne;omega
  · intro i ne;have := out i ne;unfold workStart;omega

end Quic.CertExts.Registered
