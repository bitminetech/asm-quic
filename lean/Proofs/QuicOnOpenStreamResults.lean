import Proofs.QuicOnOpenStreamAssigned

namespace Quic.OnOpenStream

open Quic.HeapAlloc
open Quic.StreamDropRx (readLE_succ)

variable {x : Input} {i : Nat} {m n : Bytes}

theorem sameBytes {a b w : Nat} (h : readLE m a w = readLE n b w) :
    ∀ j < w, m (a + j) = n (b + j) := by
  induction w generalizing a b with
  | zero => intro j hj; omega
  | succ w ih =>
    rw [readLE_succ, readLE_succ] at h
    have := UInt8.toNat_lt (m a)
    have := UInt8.toNat_lt (n b)
    intro j hj
    cases j with
    | zero => simp only [Nat.add_zero]; apply UInt8.toNat_inj.mp; omega
    | succ j =>
      rw [show a + j.succ = a + 1 + j by omega, show b + j.succ = b + 1 + j by omega]
      exact ih (by omega) j (by omega)

theorem word_eq {a j : Nat} (h : readLE m a 8 = readLE n a 8)
    (inside : ¬ (j < a ∨ a + 8 ≤ j)) : m j = n j := by
  have := sameBytes h (j - a) (by omega)
  rwa [Nat.add_sub_of_le (by omega : a ≤ j)] at this

theorem unique (h : x.ArenaAfter m) (k : x.ArenaAfter n) (j : Nat) (hj : j < x.extent) :
    m j = n j := by
  unfold Input.ArenaAfter at h k
  cases pick : x.opened with
  | none =>
    rw [pick] at h k
    exact (h j hj).trans (k j hj).symm
  | some i =>
    have a : x.Assigned i m := by simpa only [pick] using h
    have b : x.Assigned i n := by simpa only [pick] using k
    by_cases ctr : j < x.layout.base.conn + 2152 ∨ x.layout.base.conn + 2160 ≤ j
    · by_cases sd : ∀ t ∈ (x.assigned i).assignments,
          j < x.layout.base.slot t.slot + 32 ∨ x.layout.base.slot t.slot + 40 ≤ j
      · exact (a.frame j hj (.inr ctr) sd).trans (b.frame j hj (.inr ctr) sd).symm
      · apply Classical.byContradiction
        intro neq
        apply sd
        intro t ht
        exact Decidable.byContradiction fun bad =>
          neq (word_eq ((a.ids t ht).trans (b.ids t ht).symm) bad)
    · exact word_eq (a.count.trans b.count.symm) ctr

def appended (x : Input) (j : Nat) :=
  UInt8.ofBitVec (Action.stateByte (fun k => (x.actions k).toBitVec) x.notification j)

theorem copied (no : x.opened = none) (ok : 24 + x.count + 40 ≤ x.capacity)
    (handle : readLE m (24 + x.count + 24) 8 = readLE x.event 16 8)
    (tag : readLE m (24 + x.count + 32) 8 = x.tag)
    (frame : ∀ j < x.capacity, (j < 24 + x.count + 24 ∨ 24 + x.count + 40 ≤ j) →
      m j = appended x j) (j : Nat) (hj : j < x.capacity) : m j = x.actionsAfter j := by
  have yes : x.notification = some ⟨x.count + 40, 24 + x.count, ⟨6,40⟩⟩ := by
    simp [Input.notification, Action.append, Action.listHeader, ok]
  simp only [Input.actionsAfter, no, Option.isSome_none, Bool.false_eq_true, if_false,
    Input.notified, yes]
  split
  · rename_i inside
    by_cases first : j < 24 + x.count + 32
    · have eq := sameBytes handle (j - (24 + x.count + 24)) (by omega)
      rwa [Nat.add_sub_of_le (by omega : 24 + x.count + 24 ≤ j)] at eq
    · have eq := sameBytes (show readLE m (24 + x.count + 32) 8 = readLE x.event 24 8 from tag)
        (j - (24 + x.count + 32)) (by omega)
      rw [Nat.add_sub_of_le (by omega : 24 + x.count + 32 ≤ j)] at eq
      exact eq.trans (congrArg x.event (by omega))
  · rw [frame j hj (by omega), appended, yes]

theorem declined (no : x.opened = none) (short : ¬24 + x.count + 40 ≤ x.capacity) :
    x.status = 1 ∧ x.actionsAfter = x.actions := by
  have fail : x.status = 1 := by
    simp [Input.status, no, Input.notification, Action.append, Action.status, Action.listHeader, short]
  exact ⟨fail, (rollback (by rw [fail]; decide)).2.2⟩

end Quic.OnOpenStream
