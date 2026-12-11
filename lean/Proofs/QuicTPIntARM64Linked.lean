import Expected.QuicTPIntARM64Linked
import Proofs.QuicTPIntARM64Trace
import Proofs.QuicTPIntLinked

namespace Quic.TPInt.ARM64

theorem linked_equal : ARM64LinkedExpected := by
  intro p
  cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (Linked.binding_equal _).2.2.2, call_equal _, trace_equal _⟩

end Quic.TPInt.ARM64
