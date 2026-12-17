import Proofs.QuicStreamNewLease

namespace Quic.StreamNew.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (submem subvalid subinside)

variable {prof : Profile} {p : Buffers} {mem m t : Bytes} {l : Layout} {v w x : Address}
  {pick : Option Nat}


theorem Geometry.liftAllocation (g : Geometry prof p) (room : Room p l)
    (align : p.sp.toNat % 8 = 0) {event : AllocSlot.Registered.Event}
    (ok : AllocSlot.Registered.permitted (key prof p l pick) (allocText prof) prof.stack event) :
    inScope prof p (allocation event) := by
  refine ⟨⟨_,Part.member .alloc _ _,ok.1⟩, ?_⟩
  have safe := ok.2
  obtain ⟨arg,out⟩ := g.cells align
  have count := g.state (off := 936) (w := 8) room.metadata (by decide)
  cases h : event.data with
  | none => simp [allocation,h]
  | some op =>
    obtain ⟨access, addr, n⟩ := op
    rw [h] at safe
    cases access with
    | read =>
      simp only [allocation,h,List.forall_mem_singleton]
      rcases safe with table|cnt|stride|stack
      · exact Or.inl (subinside (g.tableInside room) table)
      · exact Or.inl (subinside count cnt)
      · exact Or.inr (Or.inr (subinside arg.read stride))
      · exact Or.inr (Or.inr (subinside g.stackSlot stack))
    | write =>
      simp only [allocation,h,List.forall_mem_singleton]
      rcases safe with table|slot
      · exact Or.inl (subinside (g.tableInside room) table)
      · exact Or.inr (subinside out.write slot)

theorem Geometry.allocatedTrace (g : Geometry prof p) (room : Room p l)
    (align : p.sp.toNat % 8 = 0) {events : List AllocSlot.Registered.Event}
    (ok : ∀ e ∈ events, AllocSlot.Registered.permitted (key prof p l pick) (allocText prof) prof.stack e) :
    Scoped prof p (events.map allocation) := by
  intro event mem
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
  exact g.liftAllocation room align (ok e he)

theorem Geometry.allocOutside (g : Geometry prof p) (room : Room p l)
    (v : Address) (away : ¬ p.stateRegion.Contains v)
    (notOutput : ¬ (Region.mk (outCell prof p) 8).Contains v) :
    ¬ AllocSlot.Registered.Changed (key prof p l (selected l m)) v.toNat := by
  rintro ⟨d, found, out|slot⟩
  · exact notOutput out
  · obtain ⟨i,rfl,valid,_⟩ := first (l := l) (m := m) found
    apply away
    apply submem (g.tableInside room)
    change (ptr p l.base.table).toNat + i * StreamAt.stride ≤ v.toNat ∧
      v.toNat < (ptr p l.base.table).toNat + i * StreamAt.stride + StreamAt.stride at slot
    unfold Region.Contains
    dsimp only [StreamAt.stride]
    unfold StreamAt.stride at slot
    omega

end Quic.StreamNew.Registered
