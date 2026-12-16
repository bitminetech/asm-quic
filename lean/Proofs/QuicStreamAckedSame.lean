import Proofs.QuicStreamAckedInvoke
import Proofs.QuicDropSpaceRecordsWords

namespace Quic.StreamAcked
open Quic.HeapAlloc (Bytes Write readLE)
open Quic.StreamAdvance

/-- The RV64 path skips the store when the incoming interval is already
    covered. The reference writes the unchanged frontier in that case. -/
theorem same_frontier (s : Nat) (m : Bytes) : (bump s (frontier s m)).apply m = m := by
  have same : (bump s (frontier s m)).apply m =
      DropSpaceRecords.writeWord m (frontierField s) (DropSpaceRecords.readWord m (frontierField s)) := by
    funext i
    simp only [bump,frontier,wordNat,Write.apply,DropSpaceRecords.writeWord]
    split
    next h =>
      have fit : i - frontierField s < 8 := by omega
      let j := i - frontierField s
      have eq : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
        unfold j; omega
      change (EthLib.Base.ByteOrder.toLE 8 (readLE m (frontierField s) 8)).getD j 0 =
        (EthLib.Base.ByteOrder.toLE 8 (readLE m (frontierField s) 8))[j]'fit
      rcases eq with a|a|a|a|a|a|a|a <;> simp only [a] <;> rfl
    next => rfl
  exact same.trans (DropSpaceRecords.writeRead _ _)

end Quic.StreamAcked
