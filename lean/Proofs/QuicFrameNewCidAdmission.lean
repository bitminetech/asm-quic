import Reference.QuicFrameNewCid

namespace Quic.FrameNewCid

set_option maxHeartbeats 2000000

/-- The two active sequence numbers after applying the selected action. -/
def ids (c : Controls) (seq : Nat) (a : Action) : Nat × Nat :=
  match a with
  | .keep => (c.inUse,c.extra)
  | .installCurrent => (seq,c.extra)
  | .installSpare => (c.inUse,seq)
  | .promote => (c.extra,absent)
  | .promoteAndFill => (c.extra,seq)
  | .clearSpare => (c.inUse,absent)

structure Live (c : Controls) : Prop where
  active : c.inUse < 2^62
  extra : c.extra = absent ∨ c.extra < 2^62
  distinct : c.inUse ≠ c.extra
  useFloor : c.floor ≤ c.inUse
  spareFloor : c.floor ≤ c.extra

/-- Each old or newly issued ID is still live or has been queued for
retirement. An earlier unsent retirement survives every accepted frame. -/
theorem admission {c : Controls} {seq prior f r : Nat} {a : Action}
    (valid : Live c) (bounded : seq < 2^62) (order : prior ≤ seq)
    (ok : decideFrame c seq prior = .accept f r a) :
    let next := ids c seq a
    f = max c.floor prior ∧ f ≤ next.1 ∧ f ≤ next.2 ∧
    next.1 < 2^62 ∧ (next.2 = absent ∨ next.2 < 2^62) ∧ next.1 ≠ next.2 ∧
    (c.queued ≠ absent → r = c.queued) ∧
    (c.inUse = next.1 ∨ c.inUse = next.2 ∨ c.inUse = r) ∧
    (c.extra = absent ∨ c.extra = next.1 ∨ c.extra = next.2 ∨ c.extra = r) ∧
    (seq = next.1 ∨ seq = next.2 ∨ seq = r) := by
  obtain ⟨active,extra,distinct,useFloor,spareFloor⟩ := valid
  unfold decideFrame at ok
  simp only [retire,absent] at *
  repeat' split at ok
  all_goals cases ok <;> simp [ids,absent] <;> omega

theorem rollback (state packet : Quic.HeapAlloc.Bytes) (q : Request)
    (fail : (reference state packet q).status ≠ 0) :
    (reference state packet q).arena = state := by
  unfold reference at *
  split at fail
  · unfold applyFrame at fail
    split at fail <;> exact (fail rfl).elim
  · rfl

end Quic.FrameNewCid
