import Expected.QuicRecordGoneLinked

namespace Quic.RecordGone.Linked

theorem incoming_targets : IncomingExpected := by
  unfold IncomingExpected
  intro p k slide
  rw [BitVec.add_assoc, BitVec.add_comm slide _, ← BitVec.add_assoc]
  cases p <;> cases k <;> constructor <;> first | decide +kernel | rfl

theorem nested_targets : NestedExpected := by
  unfold NestedExpected
  intro p k slide
  rw [BitVec.add_assoc, BitVec.add_comm slide _, ← BitVec.add_assoc]
  cases p <;> cases k <;> constructor <;> first | decide +kernel | rfl

end Quic.RecordGone.Linked
