import Proofs.QuicConfirmPhase

namespace Quic.DiscardSpace.Registered

open Quic.HeapAlloc (Bytes)
open Quic.DropSpaceRecords (readWord writeRead writeWord)

theorem handshake_bytes {m : Bytes} {c : Nat} (lo : readWord m 0 = c)
    (hi : readWord m 8 = 1) : Same 16 m (Confirm.handshake c) := by
  have raw : writeWord (writeWord m 0 c) 8 1 = m := by
    rw [← lo,writeRead,← hi,writeRead]
  intro i fit
  calc
    m i = writeWord (writeWord m 0 c) 8 1 i := congrFun raw.symm i
    _ = Confirm.handshake c i := by
      unfold Confirm.handshake writeWord
      by_cases h : 8 ≤ i
      · simp only [dif_pos (show 8 ≤ i ∧ i < 8+8 by omega)]
      · simp only [dif_neg (show ¬ (8 ≤ i ∧ i < 8+8) by omega),
          dif_pos (show 0 ≤ i ∧ i < 0+8 by omega)]

end Quic.DiscardSpace.Registered
