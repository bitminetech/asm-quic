import Expected.QuicRingTidyLinked

namespace Quic.RingTidy.Linked

theorem targets_match : TargetsExpected := by
  intro profile
  cases profile <;> decide +kernel

theorem loaded_target : LoadedTargetExpected := by
  intro profile load site bytes linked
  obtain ⟨entryEq, member, callEq, _⟩ := linked
  have verified := List.all_eq_true.mp (targets_match profile) site member
  simp only [Bool.and_eq_true, beq_iff_eq] at verified
  have delta := verified.2
  rw [load.callIdentity, load.entryIdentity, callEq, entryEq]
  rw [BitVec.add_assoc, BitVec.add_comm load.slide, ← BitVec.add_assoc,
    BitVec.add_assoc (entry profile) (BitVec.ofNat 64 site.offset), delta]
  exact congrArg (· + load.slide) (BitVec.add_zero (entry profile))

end Quic.RingTidy.Linked
