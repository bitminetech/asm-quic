import Proofs.QuicStreamAckedMoveSpace

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers} {b : Bool}
variable {v : Address} {n : Nat}

theorem Geometry.offset_in (g : Geometry pr p)
    (h : (moveLayout p pr b).offsetRegion.Contains v) : (p.stackWrite pr).Contains v :=
  g.move_offset (b := b) (n := 1) h

theorem Geometry.stack_in (g : Geometry pr p)
    (h : ((moveLayout p pr b).stackRead pr).Contains v) : (p.stackWrite pr).Contains v :=
  g.move_read (b := b) (n := 1) h

theorem Geometry.local_in (g : Geometry pr p)
    (h : ((moveLayout p pr b).stackWrite pr).Contains v) : (p.stackWrite pr).Contains v :=
  g.move_write (b := b) (n := 1) h

theorem Geometry.offsetApart (g : Geometry pr p) (b : Bool) :
    (moveLayout p pr b).offsetRegion.Disjoint ((moveLayout p pr b).stackRead pr) := by
  intro v off st
  have base := g.move_base b
  have arg := g.offset_nat_eq
  change (p.offsetPtr pr).toNat ≤ v.toNat ∧ _ at off
  change _ ∧ v.toNat < ((moveLayout p pr b).stackBase pr).toNat + (48+pr.stack) at st
  omega

theorem Geometry.grant_valid (g : Geometry pr p) {r : Region}
    (within : inside (p.stackWrite pr) r.base r.size) : r.Valid :=
  Nat.le_trans (g.stack_read within).2 g.stackValid

theorem Geometry.moveRet (_g : Geometry pr p) (bound : Bound d p) (b : Bool) :
    (p.code pr).Contains (moveLayout p pr b).ret := by
  have pos := bound.within (moveSite b)
  rw [bound.ret] at pos
  exact pos

set_option maxHeartbeats 800000 in
theorem Geometry.motion (g : Geometry pr p) (align : p.sp.toNat % 16 = pr.stack)
    (bound : Bound d p) (eng : Engines d p) (b : Bool) :
    StreamAdvance.Registered.Geometry pr (moveLayout p pr b) := by
  let c := moveLayout p pr b
  obtain ⟨body,heap,remove,apart,apartR,apartH⟩ := eng.images b
  have stack : ∀ v, (c.stackRead pr).Contains v → (p.stackRead pr).Contains v :=
    fun _ h => Registered.stack_in (g.stack_in (b := b) h)
  have offset : ∀ v, c.offsetRegion.Contains v → (p.stackRead pr).Contains v :=
    fun _ h => Registered.stack_in (g.offset_in (b := b) h)
  have ret := g.moveRet bound b
  have protect := g.protect_code ret
  refine ⟨⟨g.aligned.1,?_⟩,?_,g.stateValid,g.grant_valid g.offsetInside,
    g.grant_valid (g.move_stack b),body.1,heap.1,remove.1,?_,?_,?_,?_,?_,?_,apart,?_⟩
  · change (p.offsetPtr pr).toNat % 8 = 0
    rw [g.offset_nat_eq,← g.arg_nat]
    have := g.arg_align align
    omega
  · change 48 ≤ (p.childSP pr).toNat
    have := g.move_space
    have := g.child_nat
    omega
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl
    · exact remove.2.1
    · exact fun v h => remove.2.2.1 v (offset _ h)
    · exact fun v h => remove.2.2.1 v (stack _ h)
    · exact apartR
    · exact apartH
  · exact remove.2.2.2 _ ret
  · exact fun v a h => g.stateApart v a (offset _ h)
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact fun v a h => g.stateApart v a (stack _ h)
    · exact body.2.1
    · exact heap.2.1
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact g.offsetApart b
    · exact fun v h => body.2.2.1 v (offset _ h)
    · exact fun v h => heap.2.2.1 v (offset _ h)
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact fun v h => body.2.2.1 v (stack _ h)
    · exact fun v h => heap.2.2.1 v (stack _ h)
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact fun h => protect (Or.inl h)
    · exact fun h => protect (Or.inr (g.stack_in (b := b) h))
    · exact body.2.2.2 _ ret
    · exact heap.2.2.2 _ ret

end Quic.StreamAcked.Registered
