import Proofs.QuicPacketBuildReadWord
import Proofs.QuicPacketBuildVarint

namespace Quic.PacketBuild.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (wordAt submem subinside)

variable {p : Profile} {b : Buffers} {j : VarField} {m t u : Bytes}
    {slots : List (Nat × Address)}

theorem includes {base : Address} {n m : Nat} (fit : n ≤ m) : inside ⟨base,m⟩ base n :=
  ⟨Nat.le_refl _,Nat.add_le_add_left fit _⟩

theorem VarField.outStack (g : Geometry p b) :
    inside (b.stack p) (VarField.out p b) 16 :=
  subinside (Geometry.scratchStack p b) (VarField.outArea g)

theorem VarField.inputApart (g : Geometry p b) :
    (Region.mk (input p b) 8).Disjoint (area p b) := by
  intro v hit overlap
  simp only [Region.Contains,area,inputNat g,outNat g] at hit overlap
  omega

theorem Geometry.childStack (g : Geometry p b) : inside (b.stack p) (childSP p b) p.stack := by
  have := g.below
  simp only [inside,Buffers.stack,childSP,g.nested_sp,g.fp_nat,g.stack_nat]
  unfold writable depth at *
  omega

theorem VarField.returnApart (g : Geometry p b) :
    (Region.mk (childSP p b) p.stack).Disjoint (VarField.area p b) := by
  intro v ret output
  have := g.below
  have := g.fp_nat
  simp only [Region.Contains,childSP,Geometry.nested_sp g,area,VarField.outNat g] at ret output
  unfold writable depth at *
  omega

theorem VarField.outAddress (g : Geometry p b) (v : Address)
    (away : ¬ (VarField.area p b).Contains v) {n : Nat} (small : n ≤ 8) :
    ∀ i < 8+n, v ≠ VarField.out p b + BitVec.ofNat 64 i := by
  rintro i hi rfl
  apply away
  exact offset_in (VarField.outValid g) (a := VarField.out p b) (w := 16)
    (includes (Nat.le_refl 16)) (by omega)

theorem VarField.wireHit (g : Geometry p b) {i : Nat} (hi : i < 8) :
    (VarField.area p b).Contains (Vput.wireAddress (VarField.out p b) i) :=
  offset_in (VarField.outValid g) (a := VarField.out p b) (w := 16)
    (includes (Nat.le_refl 16)) (d := 8+i) (by omega)

structure Encoded (p : Profile) (b : Buffers) (j : VarField)
    (t : Bytes) : Prop where
  size : wordAt t (VarField.out p b) = BitVec.ofNat 64 (j.encoded b).length
  wire : ∀ i (hi : i < (j.encoded b).length),
    t (Vput.wireAddress (VarField.out p b) i).toNat = (j.encoded b)[i]

structure Served (p : Profile) (b : Buffers) (j : VarField)
    (m t : Bytes) : Prop extends Encoded p b j t where
  kept : ∀ v : Address, ¬ (VarField.area p b).Contains v → t v.toNat = m v.toNat

theorem Encoded.preserve (out : Encoded p b j t) (g : Geometry p b)
    (same : ∀ v : Address, (VarField.area p b).Contains v → u v.toNat = t v.toNat) :
    Encoded p b j u := by
  refine ⟨?_,fun i hi => (same _ (VarField.wireHit g (Nat.lt_of_lt_of_le hi (j.small _)))).trans
    (out.wire i hi)⟩
  exact (sameWord (VarField.outValid g) (includes (by change 8 ≤ 16;decide)) same).trans out.size

theorem Served.install (out : Served p b j t u)
    (g : Geometry p b) (bank : Installed p b m t slots)
    (fresh : ∀ d ∈ slots.map Prod.fst,
      bodyStart p + 16 + 16 ≤ d ∨ d+8 ≤ bodyStart p + 16) :
    Installed p b m u slots := by
  refine ⟨fun v away => (out.kept v (fun hit => away (submem (VarField.outArea g) hit))).trans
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
  simp only [Region.Contains,VarField.area,VarField.outNat g,eq] at hit overlap
  omega

end Quic.PacketBuild.Registered
