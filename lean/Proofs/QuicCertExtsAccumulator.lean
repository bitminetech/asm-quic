import Proofs.QuicCertExtsDelivery
import Proofs.QuicCertExtsEffects
import Proofs.QuicCertExtsOuter

namespace Quic.CertExts.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved)

variable {p : Profile} {b : Buffers} {m q orig : Bytes} {r : Result}

def initialArea (p : Profile) (b : Buffers) (m : Bytes) :=
  written (written (written m (b.slot p 40) (BitVec.ofNat 64 b.start))
    (b.slot p 48) 0) (b.slot p 56) 0

structure Accumulator (p : Profile) (b : Buffers) (m : Bytes) (r : Result) : Prop where
  first : wordAt m (b.slot p 40) = BitVec.ofNat 64 b.start
  beginWord : wordAt m (b.slot p 48) = lo r
  endWord : wordAt m (b.slot p 56) = hi r
  present : lo r ≠ 0 ↔ r.found = true

theorem localStore (g : Geometry p b) (m : Bytes) {k : Nat} (h : k+8 ≤ 1264) (v : Address) :
    LocalChange p b m (written m (b.slot p k) v) := by
  apply ChangedWithin.store
  · rw [g.stageOffset (by omega)]
    unfold workStart
    omega
  · rw [g.stageOffset (by omega)]
    omega

theorem areaLocal (g : Geometry p b) (m : Bytes) :
    LocalChange p b m (initialArea p b m) :=
  ChangedWithin.chain (localStore g m (k := 40) (by decide) _)
    (ChangedWithin.chain (localStore g _ (k := 48) (by decide) _)
      (localStore g _ (k := 56) (by decide) _))

theorem Accumulator.start (g : Geometry p b) (m : Bytes) :
    Accumulator p b (initialArea p b m) reject := by
  have x := g.stageOffset (off := 40) (by decide)
  have y := g.stageOffset (off := 48) (by decide)
  have z := g.stageOffset (off := 56) (by decide)
  unfold initialArea
  refine ⟨?_,?_,wordWritten _ _ _,by decide⟩
  · rw [wordPreserved _ _ _ _ (.inr (by omega)),wordPreserved _ _ _ _ (.inr (by omega)),wordWritten]
  · rw [wordPreserved _ _ _ _ (.inr (by omega)),wordWritten]
    rfl

theorem Accumulator.work (a : Accumulator p b m r) (g : Geometry p b)
    (h : Work p b m q) : Accumulator p b q r := by
  have x := g.stageOffset (off := 40) (by decide)
  have y := g.stageOffset (off := 48) (by decide)
  have z := g.stageOffset (off := 56) (by decide)
  exact ⟨(ChangedWithin.word h (.inr (by omega))).trans a.first,
    (ChangedWithin.word h (.inr (by omega))).trans a.beginWord,
    (ChangedWithin.word h (.inr (by omega))).trans a.endWord,a.present⟩

theorem Accumulator.above {n : Nat} (a : Accumulator p b m r) (g : Geometry p b)
    (h : ChangedWithin ((b.stage p).toNat+64) n m q) : Accumulator p b q r := by
  have x := g.stageOffset (off := 40) (by decide)
  have y := g.stageOffset (off := 48) (by decide)
  have z := g.stageOffset (off := 56) (by decide)
  exact ⟨(h.word (.inl (by omega))).trans a.first,(h.word (.inl (by omega))).trans a.beginWord,
    (h.word (.inl (by omega))).trans a.endWord,a.present⟩

end Quic.CertExts.Registered
