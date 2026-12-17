import Proofs.QuicOnOpenStreamReference
import Proofs.QuicAssignIDsGeometry

namespace Quic.OnOpenStream

open Quic.HeapAlloc
open Quic.Baseline (Address Region)

def locator (x : Input) (base loc : Address) : AssignIDs.Layout :=
  ⟨base, loc, x.extent, x.connections, Slot.index x.handle, x.streams, x.heap⟩

structure Prepared (x : Input) (i : Nat) : Prop where
  valid : Valid x
  active : x.Active
  created : StreamNew.Created x.layout x.arena (x.allocated i) x.members i
  staged : ∃ r, StreamNew.decode r = x.request

namespace Prepared

variable {x : Input} {i : Nat} (p : Prepared x i)

include p

theorem earlier (a : Nat) (le : a + 8 ≤ x.layout.base.root) :
    readLE (x.allocated i) a 8 = readLE x.arena a 8 := by
  obtain ⟨r, hr⟩ := p.staged
  have pre := StreamNew.root_before (p.valid.bounds p.active) i
  have eq := StreamNew.readFrame x.layout x.arena r i a 8 (.inl (by omega)) (.inl le)
  unfold StreamNew.install at eq
  rw [hr] at eq
  exact eq

theorem linked (s : AssignIDs.Stream) (mem : s ∈ (x.pending i).newestFirst) :
    s.slot < x.streams := by
  have slot : s.slot ∈ i :: x.members := List.mem_map_of_mem (f := AssignIDs.Stream.slot) mem
  obtain ⟨xs, ys, eq⟩ := List.append_of_mem slot
  have links := p.created.links
  rw [eq] at links
  exact (StreamFree.Links.locate links).2.1

theorem ids (s : AssignIDs.Stream) (mem : s ∈ (x.pending i).newestFirst) :
    readLE (x.allocated i) (x.layout.base.slot s.slot + 32) 8 = idValue s := by
  obtain ⟨r, hr⟩ := p.staged
  have inst : x.allocated i = StreamNew.install x.layout x.arena r i := by
    unfold StreamNew.install
    rw [hr]
    rfl
  rw [inst]
  rcases List.mem_cons.mp mem with eq|old
  · subst s
    apply StreamNew.field_word (p.valid.bounds p.active) p.created.first.1
    simp [StreamNew.fields, hr, Input.request, idValue]
  · have neq : s.slot ≠ i := by
      intro eq
      have yes : s.slot ∈ x.members := List.mem_map_of_mem (f := AssignIDs.Stream.slot) old
      exact (List.nodup_cons.mp p.created.unique).1 (eq ▸ yes)
    rw [StreamNew.other_slot (p.valid.bounds p.active) neq _ _ 32 8 (by decide)]
    exact (p.valid.history p.active).ids s old

theorem wellFormed {base loc : Address} (state : (Region.mk base x.extent).Valid)
    (word : (Region.mk loc 8).Valid) (ba : base.toNat % 8 = 0) (la : loc.toNat % 8 = 0) :
    AssignIDs.WellFormed (locator x base loc) (x.pending i) := by
  have v := p.valid
  have h := v.history p.active
  refine ⟨state, word, ba, la, v.connBound, (v.matched p.active.1).1, v.streamBound,
    v.extent, Nat.le_of_lt v.usable, v.extent_lt, v.aligned, p.linked,
    ⟨h.valid.1, h.valid.2.1, p.created.unique⟩, ?_⟩
  intro s mem
  rcases List.mem_cons.mp mem with eq|old
  · subst s
    simp
  · exact h.localHistory s old

end Prepared

end Quic.OnOpenStream
