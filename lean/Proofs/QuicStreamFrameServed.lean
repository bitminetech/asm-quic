import Proofs.QuicStreamFrameVarint

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (wordAt submem subinside)

variable {p : Profile} {b : Buffers} {j : Field} {m t u : Bytes}
    {h : representable b.q} {slots : List (Nat × Address)}

theorem Field.outStack (j : Field) (g : Geometry p b) :
    inside (b.stack p) (j.out p b) 16 :=
  subinside (Geometry.scratchStack p b) (j.outArea g)

theorem Field.inputApart (j : Field) (g : Geometry p b) :
    (Region.mk (j.input b) 8).Disjoint (j.area p b) := by
  intro v source output
  have hit := submem (j.outArea g) output
  rcases j.inputHit g with k|k
  · exact (g.protectedRead (by simp [Buffers.inputs]) (submem k source)).2.2.2 hit
  · exact (g.protectedRead (by simp [Buffers.inputs]) (submem k source)).2.2.2 hit

theorem Field.returnApart (j : Field) (g : Geometry p b) :
    (Region.mk (childSP p b) p.stack).Disjoint (j.area p b) := by
  intro v ret output
  have := g.below
  have := g.fp_nat
  simp only [Region.Contains,childSP,Geometry.nested_sp g,area,j.outNat g] at ret output
  unfold writable depth at *
  omega

theorem Field.outAddress (j : Field) (g : Geometry p b) (v : Address)
    (away : ¬ (j.area p b).Contains v) {n : Nat} (small : n ≤ 8) :
    ∀ i < 8+n, v ≠ j.out p b + BitVec.ofNat 64 i := by
  rintro i hi rfl
  apply away
  exact offset_in (j.outValid g) (a := j.out p b) (w := 16)
    (includes (Nat.le_refl 16)) (by omega)

theorem Field.wireHit (j : Field) (g : Geometry p b) {i : Nat} (hi : i < 8) :
    (j.area p b).Contains (Vput.wireAddress (j.out p b) i) :=
  offset_in (j.outValid g) (a := j.out p b) (w := 16)
    (includes (Nat.le_refl 16)) (d := 8+i) (by omega)

structure Encoded (p : Profile) (b : Buffers) (h : representable b.q) (j : Field)
    (t : Bytes) : Prop where
  size : wordAt t (j.out p b) = BitVec.ofNat 64 (j.encoded b.q h).length
  wire : ∀ i (hi : i < (j.encoded b.q h).length),
    t (Vput.wireAddress (j.out p b) i).toNat = (j.encoded b.q h)[i]

structure Served (p : Profile) (b : Buffers) (h : representable b.q) (j : Field)
    (m t : Bytes) : Prop extends Encoded p b h j t where
  kept : ∀ v : Address, ¬ (j.area p b).Contains v → t v.toNat = m v.toNat

theorem Encoded.preserve (out : Encoded p b h j t) (g : Geometry p b)
    (same : ∀ v : Address, (j.area p b).Contains v → u v.toNat = t v.toNat) :
    Encoded p b h j u := by
  refine ⟨?_,fun i hi => (same _ (j.wireHit g (Nat.lt_of_lt_of_le hi (j.small _ h)))).trans
    (out.wire i hi)⟩
  exact (sameWord (j.outValid g) (includes (by change 8 ≤ 16;decide)) same).trans out.size

theorem Served.first (second : Served p b h .streamOffset t u)
    (first : Encoded p b h .streamID t) (g : Geometry p b) : Encoded p b h .streamID u := by
  apply first.preserve g
  intro v live
  apply second.kept
  intro hit
  simp only [Region.Contains,Field.area,Field.outNat _ g,Field.index] at live hit
  omega

theorem Served.install (out : Served p b h j t u)
    (g : Geometry p b) (bank : Installed p b m t slots)
    (fresh : ∀ d ∈ slots.map Prod.fst,
      bodyStart p + j.index + 16 ≤ d ∨ d+8 ≤ bodyStart p + j.index) :
    Installed p b m u slots := by
  refine ⟨fun v away => (out.kept v (fun hit => away (submem (j.outArea g) hit))).trans
    (bank.outside v away),?_,bank.aligned⟩
  intro d w live
  obtain ⟨fit,eq,_⟩ := bank.aligned d w live
  refine Eq.trans ?_ (bank.value d w live)
  apply sameWord (r := ⟨cell p b d,8⟩) (Quic.StreamFree.Registered.subvalid g.scratch fit)
    (includes (Nat.le_refl 8))
  intro v hit
  apply out.kept
  intro overlap
  have := fresh d (List.mem_map_of_mem live)
  simp only [Region.Contains,Field.area,j.outNat g,eq] at hit overlap
  omega

end Quic.StreamFrame.Registered
