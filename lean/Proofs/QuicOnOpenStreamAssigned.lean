import Proofs.QuicOnOpenStreamAssignment

namespace Quic.OnOpenStream

open Quic.HeapAlloc
open Quic.Baseline (Address Region)
open Quic.AssignIDs (address address_add addressNat)
open Quic.StreamDropRx (readLE_bound)

variable {x : Input} {i : Nat} {base loc : Address} {read : Address → Address} {m : Bytes}

theorem Reads.word (ram : Reads base x.extent read m) (a n : Nat) (ok : a + 8 ≤ x.extent)
    (small : n < 2^64) (val : read (address base a) = BitVec.ofNat 64 n) :
    readLE m a 8 = n := by
  rw [ram _ ok] at val
  have eq := congrArg BitVec.toNat val
  have lt : readLE m a 8 < 2^64 := readLE_bound _ _ _
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt small] using eq

theorem apart {n j a : Nat} (valid : (Region.mk base n).Valid)
    (bound : j < n) (ok : a + 8 ≤ n) (dis : j < a ∨ a + 8 ≤ j) :
    ¬ (Region.mk (address base a) 8).Contains (address base j) := by
  change base.toNat + n ≤ 2^64 at valid
  simp only [Region.Contains, addressNat (b := base) (n := a) (by omega),
    addressNat (b := base) (n := j) (by omega)]
  omega

namespace Prepared

variable (p : Prepared x i)

include p

theorem affected {a : AssignIDs.Assignment} (mem : a ∈ (x.assigned i).assignments) :
    x.layout.base.slot a.slot + 40 ≤ x.extent := by
  obtain ⟨s, hs, slot, _⟩ := AssignIDs.assignment_pending (input := x.pending i) mem
  have := ((p.valid.bounds p.active).slot_fit (p.linked s hs)).2.1
  rw [← slot]
  omega

theorem assigned
    (valid : (Region.mk base x.extent).Valid)
    (ram : Reads base x.extent read m)
    (count : read (locator x base loc).openedWord = BitVec.ofNat 64 (x.assigned i).opened)
    (ids : ∀ a ∈ (x.assigned i).assignments,
      read ((locator x base loc).idWord a.slot) = BitVec.ofNat 64 a.id)
    (frame : ∀ j < x.extent,
      (∀ r ∈ AssignIDs.changedWords (locator x base loc) (x.assigned i),
        ¬ r.Contains (address base j)) → m j = x.allocated i j) :
    x.Assigned i m := by
  have h := p.valid.history p.active
  have well : AssignIDs.Valid (x.pending i) := ⟨h.valid.1, h.valid.2.1, p.created.unique⟩
  have lim : (x.pending i).peerLimit.val ≤ 2^60 := well.1
  have hi : x.layout.base.conn + 2184 + 8 ≤ x.layout.base.table :=
    (p.valid.bounds p.active).root_fit.2.1
  have fits := p.valid.table_fit
  have off : (locator x base loc).openedWord = address base (x.layout.base.conn + 2152) := by
    unfold AssignIDs.Layout.openedWord AssignIDs.Layout.conn
    rw [address_add]
    rfl
  have pos (s : Nat) : (locator x base loc).idWord s =
      address base (x.layout.base.slot s + 32) := by
    unfold AssignIDs.Layout.idWord AssignIDs.Layout.stream
    rw [address_add]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have le : (x.assigned i).opened ≤ (x.pending i).peerLimit.val := AssignIDs.opened_valid well
    rw [off] at count
    exact ram.word _ _ (by omega) (by omega) count
  · intro a ha
    have ok := p.affected ha
    have lt := AssignIDs.assignment_id_valid well ha
    have val := ids a ha
    rw [pos] at val
    exact ram.word _ _ (by omega) (by omega) val
  · intro j hj c ss
    apply frame j hj
    intro r hr
    unfold AssignIDs.changedWords at hr
    dsimp only at hr
    split at hr
    · rename_i empty
      simp [List.isEmpty_iff.mp empty] at hr
    · rename_i nonempty
      rcases List.mem_cons.mp hr with eq|mem
      · have neq : (x.assigned i).assignments ≠ [] := fun eq =>
          nonempty (List.isEmpty_iff.mpr eq)
        rw [eq, off]
        exact apart valid hj (by omega) (c.resolve_left neq)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
        rw [pos]
        have := p.affected ha
        have := ss a ha
        exact apart valid hj (by omega) (by omega)

end Prepared

end Quic.OnOpenStream
