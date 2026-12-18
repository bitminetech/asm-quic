import Proofs.QuicCertExtsBorrow

namespace Quic.CertExts.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved)
variable {p : Profile} {b : Buffers} {m q t : Bytes} {i n : Nat} {x : Input}

/-- The four x86 spill words between the child return slot and the
    descriptor remain live during a complete DER read. -/
structure DerChange (p : Profile) (b : Buffers) (m q : Bytes) : Prop where
  area : Work p b m q
  locals : ∀ v : Address, workStart p b + 8 ≤ v.toNat →
    v.toNat + 8 ≤ (b.stage p).toNat → wordAt q v = wordAt m v

theorem DerChange.chain (h : DerChange p b m q) (z : DerChange p b q t) :
    DerChange p b m t :=
  ⟨ChangedWithin.chain h.area z.area,fun v l r => (z.locals v l r).trans (h.locals v l r)⟩

theorem DerChange.stack (h : ChangedWithin (workStart p b) (workStart p b+n) m q) (le : n ≤ 8) :
    DerChange p b m q := by
  refine ⟨fun j diff => ?_,fun v l _ => h.word (.inr (by omega))⟩
  have := h j diff
  unfold workStart at *
  omega

theorem DerChange.store (g : Geometry p b) (m : Bytes) {k : Nat} (h : k+8 ≤ 40) (v : Address) :
    DerChange p b m (written m (b.slot p k) v) := by
  have pos := g.stageOffset (off := k) (by omega)
  refine ⟨?_,fun w _ r => wordPreserved _ _ _ _ (.inr (by omega))⟩
  apply ChangedWithin.store
  · unfold workStart;omega
  · omega

theorem descriptorDelta (g : Geometry p b) (m : Bytes) (i n : Nat) :
    DerChange p b m (descriptor p b m i n) := by
  have h := DerChange.store g m (k := 0) (by decide) (BitVec.ofNat 64 n)
  simp [Buffers.slot] at h
  exact h.chain (DerChange.store g _ (k := 8) (by decide) _)

theorem effectDelta (g : Geometry p b) (m : Bytes) (r : Fields) :
    DerChange p b m (derEffect p b m r) := by
  cases r with
  | none => exact ⟨ChangedWithin.refl _ _ _,fun _ _ _ => rfl⟩
  | some v =>
    obtain ⟨tag,start,stop⟩ := v
    exact (DerChange.store g _ (k := 16) (by decide) tag).chain
      ((DerChange.store g _ (k := 24) (by decide) start).chain
      (DerChange.store g _ (k := 32) (by decide) stop))

structure Parsed (p : Profile) (b : Buffers) (m : Bytes) (v : DerNext.Content) : Prop where
  tag : wordAt m (b.slot p 16) = BitVec.ofNat 64 v.tag.toNat
  first : wordAt m (b.slot p 24) = BitVec.ofNat 64 v.start
  last : wordAt m (b.slot p 32) = BitVec.ofNat 64 v.stop

theorem parsed (g : Geometry p b) (m : Bytes) (v : DerNext.Content) :
    Parsed p b (derEffect p b m (some (BitVec.ofNat 64 v.tag.toNat,BitVec.ofNat 64 v.start,
      BitVec.ofNat 64 v.stop))) v := by
  have a := g.stageOffset (off := 16) (by decide)
  have c := g.stageOffset (off := 24) (by decide)
  have d := g.stageOffset (off := 32) (by decide)
  unfold derEffect
  refine ⟨?_,?_,wordWritten _ _ _⟩
  · rw [wordPreserved _ _ _ _ (.inr (by omega)),wordPreserved _ _ _ _ (.inr (by omega)),wordWritten]
  · rw [wordPreserved _ _ _ _ (.inr (by omega)),wordWritten]

theorem childOutcome (p : Profile) (b : Buffers) (j : Site) (i : Nat) (x : Input) :
    DerNext.results (derKey p b j i x.data.toList) = DerNext.outcome x := by
  simp only [DerNext.results,derKey,Array.toArray_toList]

end Quic.CertExts.Registered
