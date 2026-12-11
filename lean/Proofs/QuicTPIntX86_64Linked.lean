import Expected.QuicTPIntX86_64Linked
import Proofs.QuicTPIntX86_64Call
import Proofs.QuicTPIntLinked

namespace Quic.TPInt.X86_64

theorem linked_equal : X86_64LinkedExpected := by
  intro p
  cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (Linked.binding_equal _).2.2.2, call_equal _⟩

end Quic.TPInt.X86_64
