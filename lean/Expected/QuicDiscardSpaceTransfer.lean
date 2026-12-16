import Expected.QuicDiscardSpaceOutcome

namespace Quic.DiscardSpace.Registered
open Quic.HeapAlloc (Bytes Heap)
open Quic.HeapFree (allocatedBlock)
open Quic.DropSpaceRecords (readWord)
variable {m : Bytes} {n c : Nat}

/-- Ownership transferred back to the handshake caller. Only the two
    CRYPTO allocations of the selected space may have been relinquished. -/
structure AfterDiscard (a : Loan m n ⟨c,1⟩) (out : Bytes) : Prop where
  tls : readWord out (c + 2032) = readWord m (c + 2032)
  ownership : ∃ next : Heap out n, next.start = a.heap.start ∧ next.top = a.heap.top ∧
    ∀ off, (∃ b, allocatedBlock next off = some b) ↔
      Retained m ⟨c,1⟩ off ∧ (∃ b, allocatedBlock a.heap off = some b)

end Quic.DiscardSpace.Registered
