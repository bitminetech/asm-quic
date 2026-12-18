import Proofs.QuicOnStreamFrameClip
import Proofs.QuicOnStreamFrameLocal

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (wordAt wordPreserved written wordWritten Spill)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {m n mem : Bytes}
variable {r : Resources b m}

structure Packed (r : Resources b m) (p : Profile) (mem : Bytes) : Prop where
  selectedWord : wordAt mem (arg b p 0) = selected r
  cursorWord : wordAt mem (arg b p 8) = cursor r
  stopWord : wordAt mem (arg b p 16) = stop r
  shiftWord : wordAt mem (arg b p 24) = shift r

theorem Packed.keepBelow (g : Geometry p b) (h : Packed r p mem)
    (v w : Address) (lo : v.toNat+8 ≤ (b.args p).toNat) : Packed r p (written mem v w) := by
  constructor
  · have := (argLocal g (d := 0) (by decide) (by decide)).2
    rw [wordPreserved _ _ _ _ (.inl (by omega)),h.selectedWord]
  · have := (argLocal g (d := 8) (by decide) (by decide)).2
    rw [wordPreserved _ _ _ _ (.inl (by omega)),h.cursorWord]
  · have := (argLocal g (d := 16) (by decide) (by decide)).2
    rw [wordPreserved _ _ _ _ (.inl (by omega)),h.stopWord]
  · have := (argLocal g (d := 24) (by decide) (by decide)).2
    rw [wordPreserved _ _ _ _ (.inl (by omega)),h.shiftWord]

def putFour (p : Profile) (r : Resources b m) (mem : Bytes) :=
  written (written (written (written (mem) (arg b p 0) (selected r)) (arg b p 8) (cursor r)) (arg b p 16) (stop r)) (arg b p 24) (shift r)

theorem packedFour (g : Geometry p b) (r : Resources b m) (mem : Bytes)
    :
    Packed r p (putFour p r mem) := by
  unfold putFour
  have a0 := (argLocal g (d := 0) (by decide) (by decide)).2
  have a1 := (argLocal g (d := 8) (by decide) (by decide)).2
  have a2 := (argLocal g (d := 16) (by decide) (by decide)).2
  have a3 := (argLocal g (d := 24) (by decide) (by decide)).2
  constructor
  · rw [wordPreserved _ (arg b p 24) _ (arg b p 0) (by omega),
        wordPreserved _ (arg b p 16) _ (arg b p 0) (by omega),
        wordPreserved _ (arg b p 8) _ (arg b p 0) (by omega),
        wordWritten]
  · rw [wordPreserved _ (arg b p 24) _ (arg b p 8) (by omega),
        wordPreserved _ (arg b p 16) _ (arg b p 8) (by omega),
        wordWritten]
  · rw [wordPreserved _ (arg b p 24) _ (arg b p 16) (by omega),
        wordWritten]
  · rw [wordWritten]

theorem savedFour {base : Address} {saved : List Address}
    (g : Geometry p b) (r : Resources b m)
    (away : ∀ j < saved.length,
      let loc := base + BitVec.ofNat 64 (8*j)
      loc.toNat+8 ≤ (b.args p).toNat ∨ (b.args p).toNat+32 ≤ loc.toNat)
    (keep : Spill base saved mem) :
    Spill base saved (putFour p r mem) ∧ View b (putFour p r mem) mem ∧
      wordAt (putFour p r mem) (b.output+8) = wordAt mem (b.output+8) := by
  unfold putFour
  have w0 := (argLocal g (d := 0) (by decide) (by decide)).1
  have w1 := (argLocal g (d := 8) (by decide) (by decide)).1
  have w2 := (argLocal g (d := 16) (by decide) (by decide)).1
  have w3 := (argLocal g (d := 24) (by decide) (by decide)).1
  refine ⟨w3.spill away (w2.spill away (w1.spill away (w0.spill away (keep) _) _) _) _,
    (((((show View b mem mem from fun _ _ => rfl)).stack g w0.cell.read _).stack g w1.cell.read _).stack g w2.cell.read _).stack g w3.cell.read _,?_⟩
  rw [stackKeeps g w3.cell.read, stackKeeps g w2.cell.read, stackKeeps g w1.cell.read, stackKeeps g w0.cell.read]

def putThree (p : Profile) (r : Resources b m) (mem : Bytes) :=
  written (written (written (mem) (arg b p 8) (cursor r)) (arg b p 24) (shift r)) (arg b p 0) (selected r)

theorem packedThree (g : Geometry p b) (r : Resources b m) (mem : Bytes)
    (endWord : wordAt mem (arg b p 16) = stop r) :
    Packed r p (putThree p r mem) := by
  unfold putThree
  have a0 := (argLocal g (d := 0) (by decide) (by decide)).2
  have a1 := (argLocal g (d := 8) (by decide) (by decide)).2
  have a2 := (argLocal g (d := 16) (by decide) (by decide)).2
  have a3 := (argLocal g (d := 24) (by decide) (by decide)).2
  constructor
  · rw [wordWritten]
  · rw [wordPreserved _ (arg b p 0) _ (arg b p 8) (by omega),
        wordPreserved _ (arg b p 24) _ (arg b p 8) (by omega),
        wordWritten]
  · rw [wordPreserved _ (arg b p 0) _ (arg b p 16) (by omega),
        wordPreserved _ (arg b p 24) _ (arg b p 16) (by omega),
        wordPreserved _ (arg b p 8) _ (arg b p 16) (by omega),
        endWord]
  · rw [wordPreserved _ (arg b p 0) _ (arg b p 24) (by omega),
        wordWritten]

theorem savedThree {base : Address} {saved : List Address}
    (g : Geometry p b) (r : Resources b m)
    (away : ∀ j < saved.length,
      let loc := base + BitVec.ofNat 64 (8*j)
      loc.toNat+8 ≤ (b.args p).toNat ∨ (b.args p).toNat+32 ≤ loc.toNat)
    (keep : Spill base saved mem) :
    Spill base saved (putThree p r mem) ∧ View b (putThree p r mem) mem ∧
      wordAt (putThree p r mem) (b.output+8) = wordAt mem (b.output+8) := by
  unfold putThree
  have w1 := (argLocal g (d := 8) (by decide) (by decide)).1
  have w3 := (argLocal g (d := 24) (by decide) (by decide)).1
  have w0 := (argLocal g (d := 0) (by decide) (by decide)).1
  refine ⟨w0.spill away (w3.spill away (w1.spill away (keep) _) _) _,
    ((((show View b mem mem from fun _ _ => rfl)).stack g w1.cell.read _).stack g w3.cell.read _).stack g w0.cell.read _,?_⟩
  rw [stackKeeps g w0.cell.read, stackKeeps g w3.cell.read, stackKeeps g w1.cell.read]

end Quic.OnStreamFrame.Registered
