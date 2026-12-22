import Reference.QuicKeyUpdate
import Proofs.QuicNextRxKeysReference

namespace Quic.KeyUpdate

theorem size (x : Input) (d : Side) : (updated x d).length = 32 :=
  Quic.ExpandLabel.resultLength _

theorem nextValid {x : Input} (h : Valid x) : Quic.NextRxKeys.Valid (upcoming x) := by
  refine ⟨h.1,size x .client,size x .server,?_⟩
  simp [upcoming,h.2.2.2.2.2.1]

theorem phaseValid {x : Input} (h : Valid x) :
    (reference x).phase ≠ x.phase ∧ ((reference x).phase = 0 ∨ (reference x).phase = 1) := by
  change x.phase ^^^ 1 ≠ x.phase ∧ (x.phase ^^^ 1 = 0 ∨ x.phase ^^^ 1 = 1)
  rcases h.2.1 with a | a <;> rw [a] <;> decide +kernel

theorem correct {x : Input} (h : Valid x) :
    (reference x).client.length = 32 ∧ (reference x).server.length = 32 ∧
    (reference x).previous = x.currentRx ∧ (reference x).rx = x.nextRx ∧
    (reference x).tx.length = 48 ∧ (reference x).tx.drop 32 = x.txHP ∧
    (reference x).nextRx.length = 48 ∧
    (reference x).nextRx.drop 32 = (x.nextRx.drop 32).take 16 ∧
    (reference x).packetNumber = -1 ∧ (reference x).sent = 0 := by
  refine ⟨size x .client,size x .server,rfl,rfl,?_,?_,Quic.NextRxKeys.length (nextValid h),
    Quic.NextRxKeys.retained (upcoming x),rfl,rfl⟩
  · change (transmit x).length = 48
    simp [transmit,Quic.DeriveKeys.length,h.2.2.2.2.2.2]
  · change (transmit x).drop 32 = _
    have z : ((Quic.DeriveKeys.reference (own x)).take 32).length = 32 := by
      simp [Quic.DeriveKeys.length]
    have eq := List.drop_left (l₁:=(Quic.DeriveKeys.reference (own x)).take 32) (l₂:=x.txHP)
    rw [z] at eq
    exact eq

#print axioms correct
#print axioms phaseValid
end Quic.KeyUpdate
