import Proofs.QuicOnAckGoneLink

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subinside)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

theorem goneRead (g : Geometry p b)
    (hit : inside (goneBuffers p b).ram v n ∨ inside (goneBuffers p b).input v n ∨
      inside ((goneBuffers p b).stackRead p) v n) : reads p b v n := by
  rcases hit with state|arg|st
  · exact .inl state
  · exact .inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (subinside (goneArgsSpan g) arg))))
  exact .inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (subinside (goneLoan g).span st))))

theorem goneWriteSpan (g : Geometry p b) :
    inside (b.scratch p) ((goneBuffers p b).stackWrite p).base (RecordGone.Registered.totalSize p) :=
  ⟨(goneLoan g).span.1,Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) (goneLoan g).span.2⟩

theorem goneWrite (g : Geometry p b)
    (hit : inside (goneBuffers p b).ram v n ∨ inside ((goneBuffers p b).stackWrite p) v n) :
    writes p b v n := hit.imp_right fun st => subinside (goneWriteSpan g) st

end Quic.OnAck.Registered
