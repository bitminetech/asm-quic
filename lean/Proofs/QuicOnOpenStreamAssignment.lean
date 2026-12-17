import Proofs.QuicOnOpenStreamAllocation
import Proofs.QuicAssignIDsReference

namespace Quic.OnOpenStream

open Quic.HeapAlloc
open Quic.Baseline (Address Region)
open Quic.AssignIDs (address address_add)

variable {x : Input} {i : Nat} {base loc : Address} {read : Address → Address}

def Reads (base : Address) (n : Nat) (read : Address → Address) (m : Bytes) : Prop :=
  ∀ j, j + 8 ≤ n → read (address base j) = BitVec.ofNat 64 (readLE m j 8)

private theorem head (ss : List AssignIDs.Stream) :
    BitVec.ofNat 64 (StreamFree.front (ss.map AssignIDs.Stream.slot)) = AssignIDs.headWord ss := by
  cases ss <;> rfl

private theorem initial (s : AssignIDs.Stream) :
    BitVec.ofNat 64 (idValue s) = AssignIDs.initialID s := by
  obtain ⟨_, _|_⟩ := s <;> rfl

namespace Prepared

variable (p : Prepared x i)

include p

theorem list (ram : Reads base x.extent read (x.allocated i))
    (ss : List AssignIDs.Stream) (ptr : Nat)
    (links : StreamFree.Links x.layout.base (x.allocated i) ptr (ss.map AssignIDs.Stream.slot))
    (sub : ∀ s ∈ ss, s ∈ (x.pending i).newestFirst) :
    AssignIDs.listImage (locator x base loc) read ss := by
  induction ss generalizing ptr with
  | nil => trivial
  | cons s rest ih =>
    cases links with
    | cons _ valid _ _ tail =>
      have hi := ((p.valid.bounds p.active).slot_fit valid).2.1
      refine ⟨?_, ?_, ih _ tail (fun t ht => sub t (List.mem_cons_of_mem _ ht))⟩
      · unfold AssignIDs.Layout.idWord AssignIDs.Layout.stream
        rw [address_add]
        change read (address base (x.layout.base.slot s.slot + 32)) = _
        rw [ram _ (by omega), p.ids s (sub s List.mem_cons_self), initial]
      · unfold AssignIDs.Layout.stream
        rw [address_add]
        change read (address base (x.layout.base.next s.slot)) = _
        rw [ram _ (by unfold StreamFree.Layout.next; omega), tail.front_eq, head]

theorem agreement (off : read loc = x.offset) (ram : Reads base x.extent read (x.allocated i)) :
    AssignIDs.LayoutAgreement (locator x base loc) (x.pending i) read := by
  have v := p.valid
  have h := v.history p.active
  have root := (v.bounds p.active).root_fit
  have lo : 1480 ≤ x.layout.base.root := root.1
  have hi := root.2.1
  have cap := v.table_fit
  have same (a : Nat) (ok : a + 8 ≤ x.layout.base.root) :
      read (address base a) = BitVec.ofNat 64 (readLE x.arena a 8) := by
    rw [ram _ (by omega), p.earlier a ok]
  have before (a : Nat) (ok : a + 8 ≤ 2184) :
      read (address (locator x base loc).conn a) =
        BitVec.ofNat 64 (readLE x.arena (x.layout.base.conn + a) 8) := by
    unfold AssignIDs.Layout.conn
    rw [address_add]
    exact same _ (by change x.layout.base.conn + a + 8 ≤ x.layout.base.conn + 2184; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    p.list ram _ _ p.created.links (fun _ mem => mem)⟩
  · have eq := (v.matched p.active.1).2
    change read loc = BitVec.ofNat 64 x.layout.base.conn
    rw [off, ← eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact (same 0 (by omega)).trans (congrArg (BitVec.ofNat 64) v.size)
  · exact (same 8 (by omega)).trans (congrArg (BitVec.ofNat 64) v.version)
  · exact (same 912 (by omega)).trans (congrArg (BitVec.ofNat 64) v.table)
  · exact (same 920 (by omega)).trans (congrArg (BitVec.ofNat 64) v.count)
  · exact (same 928 (by omega)).trans (congrArg (BitVec.ofNat 64) v.streams)
  · exact (same 936 (by omega)).trans (congrArg (BitVec.ofNat 64) v.slots)
  · exact (same 944 (by omega)).trans (congrArg (BitVec.ofNat 64) v.heap)
  · change read (address (locator x base loc).conn 16) = AssignIDs.enabled x.history.server
    rw [before 16 (by decide), h.role]
    cases x.history.server <;> rfl
  · exact (before 2080 (by decide)).trans (congrArg (BitVec.ofNat 64) h.limit)
  · exact (before 2152 (by decide)).trans (congrArg (BitVec.ofNat 64) h.opened)
  · unfold AssignIDs.Layout.conn
    rw [address_add]
    change read (address base x.layout.base.root) = _
    rw [ram _ (by omega), p.created.links.front_eq]
    exact head (x.pending i).newestFirst

end Prepared

end Quic.OnOpenStream
