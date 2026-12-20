import Proofs.QuicStreamOutFinish

namespace Quic.StreamOut.Registered
open Quic.HeapAlloc (Bytes)

theorem finPrior {b : Buffers} {orig : Bytes} {q u : State}
    (prior : Prior b.q q) (next : finNext b orig q = .more u) : Prior b.q u := by
  unfold finNext at next
  split at next
  · unfold postRetry at next
    split at next
    · cases next
      have room := afterWithin (b := b) (orig := orig) (job := retryFin b) prior.toWithin rfl
      exact ⟨⟨room.room,room.slots⟩,prior.stream,prior.connection⟩
    · contradiction
  · cases next;exact prior

end Quic.StreamOut.Registered
