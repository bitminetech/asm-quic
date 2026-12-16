import Proofs.QuicRefAckedRetain

namespace Quic.RefAcked.Registered
open Quic.HeapAlloc (Bytes)
variable {p : Buffers} {m t : Bytes}

theorem Outcome.idle (a : Input m p) (view : View p t (stateBytes m p))
    (idle : stateBytes m p (refOffset m p).toNat = 2 ∨ stateBytes m p (refOffset m p).toNat = 7 →
      lookup (stateBytes m p) (refOffset m p).toNat = 0) : Outcome a t := by
  apply Outcome.kept a view _ (fun _ _ => rfl)
  by_cases hit : stateBytes m p (refOffset m p).toNat = 2 ∨ stateBytes m p (refOffset m p).toNat = 7
  · simp only [Result,action,if_pos hit,if_pos (idle hit)]
    exact ⟨trivial,trivial⟩
  · simp only [Result,action,if_neg hit]
    exact ⟨trivial,trivial⟩

theorem Outcome.reset (a : Input m p)
    (view : View p t (resetSlot (stateBytes m p) (lookup (stateBytes m p) (refOffset m p).toNat).toNat))
    (tag : stateBytes m p (refOffset m p).toNat = 7)
    (live : lookup (stateBytes m p) (refOffset m p).toNat ≠ 0) : Outcome a t := by
  apply Outcome.kept a view _ (a.retained live)
  simp only [Result,action,if_pos (Or.inr tag : stateBytes m p (refOffset m p).toNat = 2 ∨
    stateBytes m p (refOffset m p).toNat = 7),if_neg live,if_pos tag]
  exact ⟨trivial,trivial⟩

end Quic.RefAcked.Registered
