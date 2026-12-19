import Proofs.QuicTPReadRounds

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved subvalid)
open Quic.Vget (relativeAddress)

def count (wire : Wire) : Address := BitVec.ofNat 64 (window wire).length

def arg (p : Profile) (b : Buffers) (off : Nat) := relativeAddress (b.slot p) off

variable {p : Profile} {b : Buffers} {m t u v : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

theorem count_eq (wire : Wire) : (count wire).toNat = (window wire).length := by
  simp only [count,copy_size,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem Segment.count_min (h : Segment b m cur last wire) :
    count wire = if (last-cur).toNat ≤ 8 then last-cur else 8 := by
  have val : (last-cur).toNat = wire.length := by
    rw [h.distance,BitVec.toNat_ofNat]
    have := h.size
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [count_eq,copy_size]
  split
  · omega
  · change min wire.length 8 = 8
    omega

theorem Geometry.argNat (g : Geometry p b) (ok : i ≤ 40) :
    (arg p b i).toNat = (b.slot p).toNat + i :=
  (g.slot_part (i := i) (n := 8) (by omega) (by omega)).2

theorem Geometry.argWrite (g : Geometry p b) (ok : i ≤ 40) :
    writes p b (arg p b i) 8 :=
  .inr (g.slot_part (by omega) (by omega)).1

theorem Geometry.argFit (g : Geometry p b) (ok : i ≤ 40) : (arg p b i).toNat+8 ≤ 2^64 :=
  subvalid g.scratch (g.slot_part (i := i) (n := 8) (by omega) (by omega)).1

theorem Geometry.argChange (g : Geometry p b) (ok : i ≤ 40) (m : Bytes) (x : Address) :
    ScratchChange p b m (written m (arg p b i) x) := by
  apply ScratchChange.write (v := arg p b i) (n := 8)
  · simp only [inside,g.argNat ok];omega
  intro a away
  unfold Region.Contains at away
  simp only [written,Quic.HeapAlloc.Write.apply,away,if_false]

/-- The original cursor is reloaded after the call on every ISA. x86
    also reloads the bound. The output pair uses offsets 16 and 24. -/
structure Arguments (p : Profile) (b : Buffers) (m t : Bytes) (cur last : Address) (wire : Wire) : Prop where
  change : ScratchChange p b m t
  src : wordAt t (arg p b 32) = cur
  stop : p.stack = 8 → wordAt t (arg p b 40) = last
  size : wordAt t (arg p b 8) = count wire

theorem Arguments.prepare (g : Geometry p b)
    (save : t = written m (arg p b 32) cur)
    (bound : u = if p.stack = 8 then written t (arg p b 40) last else t)
    (len : v = written u (arg p b 8) (count wire)) :
    Arguments p b m v cur last wire := by
  have a := g.argNat (i := 8) (by decide)
  have c := g.argNat (i := 32) (by decide)
  have d := g.argNat (i := 40) (by decide)
  have before : ScratchChange p b t u := by
    rw [bound]
    split
    · exact g.argChange (by decide) _ _
    · exact .refl _ _ _
  rw [len]
  refine ⟨?_,?_,?_,wordWritten _ _ _⟩
  · have init : ScratchChange p b m t := by rw [save]; exact g.argChange (by decide) _ _
    exact (init.trans before).trans (g.argChange (by decide) _ _)
  · rw [wordPreserved _ _ _ _ (by omega),bound]
    split
    · rw [wordPreserved _ _ _ _ (by omega),save,wordWritten]
    · rw [save,wordWritten]
  · intro x86
    rw [wordPreserved _ _ _ _ (by omega),bound,if_pos x86,wordWritten]

theorem Arguments.copied (h : Arguments p b m t cur last wire) (g : Geometry p b)
    {n : Nat} (copied : Filled p b t u wire n) : Arguments p b m u cur last wire := by
  have keep (j : Nat) (lo : 8 ≤ j) (hi : j ≤ 40) :
      wordAt u (arg p b j) = wordAt t (arg p b j) :=
    copied.word (by rw [g.argNat hi];omega) (g.argFit hi)
  exact ⟨h.change.trans copied.change,(keep 32 (by decide) (by decide)).trans h.src,
    fun x86 => (keep 40 (by decide) (by decide)).trans (h.stop x86),
    (keep 8 (by decide) (by decide)).trans h.size⟩

end Quic.TPRead.Registered
