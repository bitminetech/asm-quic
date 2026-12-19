import Proofs.QuicOnLossTimerDetectorGeometry

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem subinside)

namespace Geometry
variable {p : Profile} {b : Buffers} (g : Geometry p b)
include g

theorem detectScratch : inside (b.scratch p) ((detector p b).stackWrite p).base
    (DetectLoss.Registered.totalSize p) := by
  rw [detectBase]
  unfold inside Buffers.scratch
  dsimp only
  unfold writable borrowed
  omega

theorem detectReadLease {v : Address} {n : Nat}
    (h : inside (detector p b).ram v n ∨ inside (detector p b).input v n ∨
      inside ((detector p b).stackRead p) v n) :
    inside b.input v n ∨ inside b.arena v n ∨ inside (b.stack p) v n := by
  rcases h with state | args | stk
  · exact .inr (.inl state)
  · exact .inr (.inr (subinside g.detectArgs args))
  · exact .inr (.inr (subinside g.detectRead stk))

theorem detectWriteLease {v : Address} {n : Nat}
    (h : inside (detector p b).ram v n ∨ inside ((detector p b).stackWrite p) v n) :
    inside b.arena v n ∨ inside (b.scratch p) v n :=
  h.imp (fun x => x) (fun x => subinside g.detectScratch x)

theorem detectReadable {v : Address}
    (h : (detector p b).ram.Contains v ∨ (detector p b).input.Contains v ∨
      ((detector p b).stackRead p).Contains v) : Readable p b v := by
  rcases h with state | args | stk
  · exact .inr (.inl state)
  · exact .inr (.inr (submem g.detectArgs args))
  · exact .inr (.inr (submem g.detectRead stk))

theorem detectMutable {v : Address}
    (h : (detector p b).ram.Contains v ∨ ((detector p b).stackWrite p).Contains v) :
    timerWrite p b v :=
  h.imp (fun x => x) g.detectWrite

end Geometry
end Quic.OnLossTimer.Registered
