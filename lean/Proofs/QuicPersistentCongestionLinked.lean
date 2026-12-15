import Expected.QuicPersistentCongestionLinked
import Proofs.QuicPersistentCongestionReference

namespace Quic.PersistentCongestion.Linked

open Quic.Put24.Contract (Profile)

theorem call_target : CallTargetExpected := by
  intro p load displacement
  have decoded : callDisplacement p = BitVec.ofNat 64 (incoming p).distance := by
    cases p <;> decide
  rw [decoded, ← displacement, load.callIdentity, load.entryIdentity,
    ← load.linkedTarget, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_comm load.slide load.displacement]

theorem collapses_iff (s : RecoveryState) (h : List Packet) (span : Word)
    (summary : ExactSummary s h span) : s.duration < span.toNat ↔ s.establishes h := by
  rw [summary]
  exact (reference s h).2.1

end Quic.PersistentCongestion.Linked
