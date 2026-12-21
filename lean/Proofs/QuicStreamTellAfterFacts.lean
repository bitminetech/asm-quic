import Expected.QuicStreamTellAfterChanges
import Proofs.QuicStreamTellClosingFacts
import Proofs.QuicStreamTellDispatch
import Proofs.QuicStreamTellEffects

namespace Quic.StreamTell.Registered
open Quic.HeapAlloc (Bytes)

theorem NoticeChanges.queueLive {l extent q fs m s dst out more}
    (h : NoticeChanges l extent q fs m s dst out more) :
    out.queue = s.queue ∧ out.freed = s.freed := by
  induction h with
  | done | short => exact ⟨rfl,rfl⟩
  | skip _ _ ih => exact ih
  | @emit f _ _ _ _ _ _ _ _ _ _ _ ih => cases f <;> exact ih

theorem ReceiveChanges.queueLive {l extent q m s dst out more}
    (h : ReceiveChanges l extent q m s dst out more) :
    out.queue.length ≤ s.queue.length ∧ out.freed = s.freed := by
  induction h with
  | empty | gap | short => exact ⟨Nat.le_refl _,rfl⟩
  | split queue _ _ _ _ _ => rw [queue];exact ⟨Nat.le_refl _,rfl⟩
  | @release m s x xs n _ _ _ _ _ queue _ _ _ _ _ _ _ _ _ ih =>
    rw [queue]
    exact ⟨Nat.le_trans ih.1 (Nat.le_succ _),ih.2⟩

def tailBudget (b : Buffers) (tx : List Nat) (xs : List Segment) :=
  453 + destructorBudget b tx xs

end Quic.StreamTell.Registered
