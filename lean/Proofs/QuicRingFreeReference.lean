import Reference.QuicRingFree

namespace Quic.RingFree

/-- The result is exactly the repository's unsigned capacity predicate. -/
theorem available_spec (count capacity : UInt64) :
    (available count capacity = 1 ↔ count.toNat < capacity.toNat) ∧
    (available count capacity = 0 ↔ ¬ count.toNat < capacity.toNat) := by
  by_cases h : count.toNat < capacity.toNat <;> simp [available, h]

end Quic.RingFree
