import Proofs.QuicOnLossTimerSpaceLink
namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem)

variable {pr : Profile} {l : Load pr} {d : Calls pr} {p : Buffers}
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000



variable {v : Address} {n : Nat}

theorem region_hit {r : Region} (valid : r.Valid) {i : Nat} (hi : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  have addr := offset_nat valid (d := i) (w := 1) hi (by decide)
  rw [Region.Contains,addr]
  omega

theorem Bound.lookup (b : Bound l d p) (k : Lookup) :
    (d k.index).actualEntry = p.child .space := by
  rw [← b.located.child, (k.facts pr).1]

theorem Bound.returning (b : Bound l d p) (k : Lookup) :
    continuation (d k.index) = p.resume pr k.index :=
  resume b.links b.located b.entry _

namespace Geometry

variable (g : Geometry pr p)
include g

theorem pn_input_nat : (p.pnInput pr).toNat = (p.fp pr).toNat + (workOffset pr + 16) := by
  rw [Buffers.pnInput,work_eq,BitVec.add_assoc,show (16 : Address) = BitVec.ofNat 64 16 by rfl,
    ← BitVec.ofNat_add]
  exact offset_nat g.frameValid (w := 8) (by change _ ≤ frame pr;cases pr <;> decide) (by decide)

theorem pn_output_nat : (p.pnOutput pr).toNat = (p.fp pr).toNat + (workOffset pr + 24) := by
  rw [Buffers.pnOutput,work_eq,BitVec.add_assoc,show (24 : Address) = BitVec.ofNat 64 24 by rfl,
    ← BitVec.ofNat_add]
  exact offset_nat g.frameValid (w := 8) (by change _ ≤ frame pr;cases pr <;> decide) (by decide)

theorem pn_distinct :
    (Region.mk (p.pnOutput pr) 8).Disjoint ⟨p.pnInput pr,8⟩ := by
  intro v h k
  simp only [Region.Contains,g.pn_output_nat,g.pn_input_nat] at h k
  omega

theorem callArea : inside (p.scratch pr) (p.childSP pr) pr.stack := by
  have := g.stack_nat
  have := g.child_nat
  have := g.fp_nat
  have := g.below
  simp only [inside,Buffers.scratch,writable,borrowed] at *
  omega

theorem pn_child :
    (Region.mk (p.pnOutput pr) 8).Disjoint ⟨p.childSP pr,pr.stack⟩ := by
  intro v h k
  simp only [Region.Contains,g.pn_output_nat,g.child_nat] at h k
  have := g.below
  have := g.fp_nat
  simp only [writable,borrowed] at *
  omega

theorem pn_separate {r : Region} (dis : (p.stack pr).Disjoint r) :
    (Region.mk (p.pnOutput pr) 8).Disjoint r :=
  fun _ hit => dis _ (submem g.pnOutput.read hit)

theorem output_apart {r : Region} (ok : r.Valid) (dis : (p.stack pr).Disjoint r)
    (i j : Nat) (hi : i < r.size) (hj : j < 8) :
    r.base + BitVec.ofNat 64 i ≠ p.pnOutput pr + BitVec.ofNat 64 j := by
  intro eq
  have inside := region_hit ok hi
  rw [eq] at inside
  exact g.pn_separate dis _ (region_hit (r := ⟨p.pnOutput pr,8⟩) g.pnOutput.fit hj) inside

end Geometry
end Quic.OnLossTimer.Registered
