import Proofs.QuicTPReadIdentity
import Proofs.QuicTPReadIDMemory
import Expected.QuicCidIsBaseline

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.Equal (address)

def countOffset : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 16
  | .linuxRV => 160
  | _ => 144

def resultOffset : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 80
  | .linuxRV => 168
  | _ => 152

def cidKey (p : Profile) (b : Buffers) (j : Identity) (target resume : Address)
    (count size : Nat) : Quic.CidIs.Registered.Public :=
  let m := address b.connection j.offset
  ⟨b.child .cid,target,b.slot p,cell p b (countOffset p),address m 8,m,
    cell p b (resultOffset p),b.stackBase p,resume,count,size⟩

variable {p : Profile} {b : Buffers} {j : Identity} {d : Nat}

theorem Geometry.cellPos (g : Geometry p b) (fit : d+8 ≤ frame p) :
    (cell p b d).toNat = (b.fp p).toNat + d :=
  offset_nat g.frameValid fit (by decide)

theorem Geometry.cellAligned (g : Geometry p b) (fit : d+8 ≤ frame p) (al : d%8 = 0) :
    (cell p b d).toNat % 8 = 0 := by
  rw [g.cellPos fit]
  have := g.fp_aligned
  omega

theorem Geometry.cidRecord (g : Geometry p b) (j : Identity) :
    inside b.record (address b.connection j.offset) 32 :=
  inside_offset g.record (by change j.offset + 32 ≤ extent;cases j <;> decide) (by decide)

theorem Geometry.cidPayload (g : Geometry p b) (j : Identity) {n : Nat} (small : n ≤ 20) :
    inside b.record (address (address b.connection j.offset) 8) n := by
  have record := g.cidRecord j
  have valid := subvalid g.record record
  have pos : (address (address b.connection j.offset) 8).toNat =
      (address b.connection j.offset).toNat + 8 :=
    offset_nat valid (d := 8) (w := 1) (by change 8+1 ≤ 32;decide) (by decide)
  apply subinside record
  simp only [inside,pos]
  omega

theorem Geometry.cidOutput (g : Geometry p b) :
    inside (b.scratch p) (cell p b (resultOffset p)) 8 :=
  g.frameWord (by cases p <;> decide) (by decide)

theorem Geometry.cidCount (g : Geometry p b) :
    inside (b.scratch p) (cell p b (countOffset p)) 8 :=
  g.frameWord (by cases p <;> decide) (by decide)

theorem Geometry.cidApart (g : Geometry p b) {n : Nat} (small : n ≤ 20) :
    let out := Region.mk (cell p b (resultOffset p)) 8
    out.Disjoint ⟨b.slot p,n⟩ ∧ out.Disjoint ⟨cell p b (countOffset p),8⟩ ∧
      out.Disjoint ⟨b.stackBase p,p.stack⟩ ∧ out.Disjoint b.record := by
  have out := g.cellPos (d := resultOffset p) (by cases p <;> decide)
  have count := g.cellPos (d := countOffset p) (by cases p <;> decide)
  have slot := g.slot_nat
  rw [g.stage_nat] at slot
  have stack := g.child_nat
  have frameRoom : p.stack ≤ (b.fp p).toNat := by
    have low := g.below
    unfold writable at low
    rw [g.fp_nat]
    omega
  have bounds : countOffset p+8 ≤ resultOffset p ∧ stageOffset p ≤ resultOffset p + 16 :=
    by cases p <;> decide
  refine ⟨?_,?_,?_,?_⟩
  · intro x left right
    simp only [Region.Contains] at left right
    omega
  · intro x left right
    simp only [Region.Contains] at left right
    omega
  · intro x left right
    simp only [Region.Contains] at left right
    omega
  · intro x left right
    exact g.recordApart (r := b.stack p) (by simp) x right
      (submem (Geometry.scratchStack p b) (submem g.cidOutput left))

end Quic.TPRead.Registered
