import Proofs.QuicOnAckDetectLink

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subinside)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

theorem detectRead (g : Geometry p b)
    (hit : inside (detectBuffers p b).ram v n ∨ inside (detectBuffers p b).input v n ∨
      inside ((detectBuffers p b).stackRead p) v n) : reads p b v n := by
  rcases hit with state|arg|st
  · exact .inl state
  · exact .inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (subinside (detectArgsSpan g) arg))))
  exact .inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (subinside (detectLoan g).span st))))

theorem detectWriteSpan (g : Geometry p b) :
    inside (b.scratch p) ((detectBuffers p b).stackWrite p).base (DetectLoss.Registered.totalSize p) :=
  ⟨(detectLoan g).span.1,Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) (detectLoan g).span.2⟩

theorem detectWrite (g : Geometry p b)
    (hit : inside (detectBuffers p b).ram v n ∨ inside ((detectBuffers p b).stackWrite p) v n) :
    writes p b v n := hit.imp_right fun st => subinside (detectWriteSpan g) st

end Quic.OnAck.Registered
