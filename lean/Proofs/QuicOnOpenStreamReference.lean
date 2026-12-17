import Requirements.QuicOnOpenStream
import Proofs.QuicStreamNewResult

namespace Quic.OnOpenStream

open Quic.HeapAlloc
open Quic.StreamDropRx (readLE_bound readLE_agree)

variable {x : Input} {r : Bytes}

theorem Valid.extent_lt (h : Valid x) : x.extent < 2^64 := by
  rw [← h.size]
  exact readLE_bound _ _ 8

theorem Valid.count_eq (h : Valid x) : (BitVec.ofNat 64 x.connections).toNat = x.connections := by
  have := h.connBound
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem Valid.table_fit (h : Valid x) : x.layout.base.table < x.extent := by
  have := h.extent
  have := h.usable
  omega

theorem Valid.matched (h : Valid x) (ok : x.offset ≠ 0) :
    Slot.index x.handle < x.connections ∧ x.offset.toNat = x.layout.base.conn := by
  have inRange : Slot.index x.handle < x.connections := by
    apply Decidable.byContradiction
    intro bad
    exact ok (by simp [Input.offset, Slot.result, Slot.resolve, h.count_eq, bad])
  have picked : x.offset = Slot.candidate 1480 2520 x.handle := by
    unfold Input.offset Slot.result Slot.resolve at ok ⊢
    rw [h.count_eq, if_pos inRange] at ok ⊢
    dsimp only at ok ⊢
    split
    · rfl
    · rename_i no
      rw [if_neg no] at ok
      exact False.elim (ok rfl)
  refine ⟨inRange, ?_⟩
  rw [picked]
  change (BitVec.ofNat 64 (1480 + Slot.index x.handle * 2520)).toNat =
    1480 + Slot.index x.handle * 2520
  have := h.connBound
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem Valid.bounds (h : Valid x) (a : x.Active) :
    StreamFree.Bounds x.layout.base x.extent :=
  ⟨h.connBound, (h.matched a.1).1, h.streamBound, Nat.le_trans h.extent (Nat.le_of_lt h.usable)⟩

theorem Valid.staged (h : Valid x) (a : x.Active) (hr : StreamNew.decode r = x.request) :
    StreamNew.Input x.layout x.extent x.arena r x.members := by
  have hist := h.history a
  exact ⟨h.bounds a, hist.header, by rw [hr]; exact (h.matched a.1).2,
    hist.valid.2.2, hist.links⟩

theorem Valid.notify (h : Valid x) : Action.Admitted x.capacity x.count ⟨6, 40⟩ :=
  ⟨h.used, h.whole, by decide, by decide⟩

theorem status_eq (x : Input) : x.status = 0 ↔ x.Sufficient := by
  simp only [Input.Sufficient, Input.status, Input.notification, Action.status,
    Action.append, Action.listHeader]
  by_cases room : 24 + x.count + 40 ≤ x.capacity <;> cases h : x.opened <;> simp [room]

theorem rollback (bad : x.status ≠ 0) :
    x.opened = none ∧ x.notification = none ∧ x.actionsAfter = x.actions := by
  have fail := mt (status_eq x).mpr bad
  unfold Input.Sufficient at fail
  have no : x.opened = none := by cases h : x.opened <;> simp_all
  have short : ¬ 24 + x.count + 40 ≤ x.capacity := fun yes => fail (.inr yes)
  have hn : x.notification = none := by
    simp [Input.notification, Action.append, Action.listHeader, short]
  exact ⟨no, hn, by funext j; simp [Input.actionsAfter, Input.notified, no, hn]⟩

theorem allocate (h : Valid x) (a : x.Active) (hr : StreamNew.decode r = x.request) :
    (x.opened = none ∧ StreamNew.status x.layout x.arena = 1 ∧
      StreamNew.result x.layout x.arena r = x.arena) ∨
    (StreamNew.status x.layout x.arena = 0 ∧ ∃ i, x.opened = some i ∧
      StreamNew.result x.layout x.arena r = x.allocated i ∧
      StreamNew.Created x.layout x.arena (x.allocated i) x.members i) := by
  by_cases room : StreamNew.enough x.layout x.arena
  · obtain ⟨s, i, _, pick, eq⟩ := StreamNew.success (r := r) room
    have inst : StreamNew.install x.layout x.arena r i = x.allocated i := by
      unfold StreamNew.install
      rw [hr]
      rfl
    exact .inr ⟨s, i, by simp [Input.opened, a, pick, StreamAt.stride], eq.trans inst,
      inst ▸ StreamNew.created (h.staged a hr) pick⟩
  · exact .inl ⟨by simp [Input.opened, a, StreamNew.exhausted.mpr room], StreamNew.failure room⟩

end Quic.OnOpenStream
