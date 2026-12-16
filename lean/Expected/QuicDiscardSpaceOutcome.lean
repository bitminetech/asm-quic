import Expected.QuicDiscardSpaceInput

namespace Quic.DiscardSpace.Registered
open Quic.HeapAlloc Quic.HeapFree
open Quic.DropSpaceRecords (Request)
variable {m : Bytes} {n : Nat} {q : Request}

/-- Record which allocations are still owned after the two releases. -/
def Retained (m : Bytes) (q : Request) (off : Nat) : Prop :=
  discarded m q = true ∨ (off ≠ send m q ∧ off ≠ receive m q)

def Outcome (a : Loan m n q) (arg out : Bytes) : Prop :=
  Result n m arg out ∧
    ∃ next : Heap out n, next.start = a.heap.start ∧ next.top = a.heap.top ∧
      ∀ off, (∃ b, allocatedBlock next off = some b) ↔
        Retained m q off ∧ (∃ b, allocatedBlock a.heap off = some b)

end Quic.DiscardSpace.Registered
