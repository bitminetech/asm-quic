import Proofs.QuicFramesOutCells
import Proofs.QuicFramesOutReadWord

namespace Quic.FramesOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (wordAt written subvalid subinside wordPreserved)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}
    {v w : Address}

/-- Child stores below the caller's frame preserve every saved word,
    including local inputs that remain live across the call. -/
theorem Installed.below (bank : Installed p b m t slots)
    (hit : inside (b.scratch p) v 8) (low : v.toNat + 8 ≤ (b.fp p).toNat)
    (eq : u = written t v w) : Installed p b m u slots := by
  subst u
  refine ⟨?_,?_,bank.aligned⟩
  · intro x outside
    have no : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8) := by
      intro h
      apply outside
      unfold Region.Contains
      unfold inside at hit
      omega
    simp only [written,Quic.HeapAlloc.Write.apply,no,if_false,bank.outside x outside]
  · intro d value mem
    have := (bank.aligned d value mem).2.1
    rw [wordPreserved _ _ _ _ (by omega),bank.value _ _ mem]

def childSP (p : Profile) (b : Buffers) := b.fp p - BitVec.ofNat 64 p.stack

def spaceInOffset : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 192
  | .linuxRV => 208
  | _ => 128

def spaceIn (p : Profile) (b : Buffers) := cell p b (spaceInOffset p)
def spaceOut (p : Profile) (b : Buffers) := cell p b (spaceInOffset p+8)

theorem Geometry.cellAlign (g : Geometry p b) {d : Nat}
    (fit : d+8 ≤ frame p) (al : d%8 = 0) : (cell p b d).toNat%8 = 0 := by
  have eq : (cell p b d).toNat = (b.fp p).toNat+d :=
    Quic.HeapAlloc.Registered.offset_nat g.frameValid fit (by decide)
  rw [eq,Nat.add_mod,al]
  have := g.fp_aligned
  omega

theorem Geometry.spaceInHit (g : Geometry p b) : inside (b.scratch p) (spaceIn p b) 8 :=
  g.frameWord (off := spaceInOffset p) (by cases p <;> decide) (by decide)

theorem Geometry.spaceOutHit (g : Geometry p b) : inside (b.scratch p) (spaceOut p b) 8 :=
  g.frameWord (off := spaceInOffset p+8) (by cases p <;> decide) (by decide)

theorem Geometry.spaceSeparate (g : Geometry p b) :
    (Region.mk (spaceOut p b) 8).Disjoint ⟨spaceIn p b,8⟩ := by
  have a : (spaceIn p b).toNat = (b.fp p).toNat + spaceInOffset p :=
    Quic.HeapAlloc.Registered.offset_nat g.frameValid
      (d := spaceInOffset p) (w := 8) (by change _ ≤ frame p; cases p <;> decide) (by decide)
  have z : (spaceOut p b).toNat = (b.fp p).toNat + (spaceInOffset p+8) :=
    Quic.HeapAlloc.Registered.offset_nat g.frameValid
      (d := spaceInOffset p+8) (w := 8) (by change _ ≤ frame p; cases p <;> decide) (by decide)
  intro x hx hy
  simp only [Region.Contains,a,z] at hx hy
  omega

end Quic.FramesOut.Registered
