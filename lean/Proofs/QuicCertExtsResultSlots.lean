import Proofs.QuicCertExtsInserted
import Proofs.QuicCertExtsBorrow

namespace Quic.CertExts.Registered
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved)

variable {p : Profile} {b : Buffers} {r : Result} {m q orig : Bytes} {rows : Directory}

def putResult (p : Profile) (b : Buffers) (m : Bytes) (r : Result) : Bytes :=
  written (written m (b.slot p 48) (lo r)) (b.slot p 56) (hi r)

def BelowTable (p : Profile) (b : Buffers) (m q : Bytes) :=
  ChangedWithin (workStart p b) ((b.stage p).toNat+96) m q

theorem BelowTable.localChange (h : BelowTable p b m q) : LocalChange p b m q := by
  intro j diff
  have := h _ diff
  omega

theorem BelowTable.locations (h : BelowTable p b m q) (l : Locations p b m rows) :
    Locations p b q rows := by
  apply l.preserve
  intro i lo _
  apply Classical.byContradiction
  intro ne
  have := h _ (Ne.symm ne)
  unfold rowAddr at lo;omega

theorem storedResult (g : Geometry p b)
    (first : wordAt m (b.slot p 40) = BitVec.ofNat 64 b.start)
    (present : lo r ≠ 0 ↔ r.found = true) :
    BelowTable p b m (putResult p b m r) ∧ Accumulator p b (putResult p b m r) r := by
  have a := g.stageOffset (off := 40) (by decide)
  have c := g.stageOffset (off := 48) (by decide)
  have z := g.stageOffset (off := 56) (by decide)
  have writtenRange : ChangedWithin ((b.stage p).toNat+48) ((b.stage p).toNat+64)
      m (putResult p b m r) := by
    apply ChangedWithin.chain (ChangedWithin.store (atByte := (b.slot p 48).toNat)
      (width := 8) m (lo r).toNat (by omega) (by omega))
    exact ChangedWithin.store _ _ (by omega) (by omega)
  refine ⟨?_,(ChangedWithin.word writtenRange (.inl (by omega))).trans first,?_,wordWritten _ _ _,present⟩
  · intro j diff
    have := writtenRange j diff
    unfold workStart;omega
  · unfold putResult
    rw [wordPreserved _ _ _ _ (.inr (by omega)),wordWritten]

theorem subtractStart {i j : Nat} (le : i ≤ j) :
    BitVec.ofNat 64 j - BitVec.ofNat 64 i = BitVec.ofNat 64 (j-i) := by
  have eq := spanSubtract i (j-i)
  rwa [Nat.add_sub_of_le le] at eq

end Quic.CertExts.Registered
