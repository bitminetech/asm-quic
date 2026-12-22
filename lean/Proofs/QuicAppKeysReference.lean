import Reference.QuicAppKeys
import Proofs.QuicDeriveSecretReference
import Proofs.QuicInstallKeysReference
import Proofs.QuicNextRxKeysReference

namespace Quic.AppKeys

theorem labelLength (d : Side) : d.label.length = 12 := by cases d <;> decide +kernel

theorem admitted {x : Input} (h : Valid x) (d : Side) : Quic.DeriveSecret.Admitted (request x d) :=
  ⟨h.2.1,by change d.label.length ≤ 32;rw [labelLength];decide,h.2.2⟩

theorem size (x : Input) (d : Side) : (traffic x d).length = 32 :=
  (Quic.DeriveSecret.sizes (request x d)).2

theorem installation {x : Input} (h : Valid x) : Quic.InstallKeys.Valid (install x) :=
  ⟨h.1,size x .client,size x .server⟩

theorem extent (x : Input) : (current x).keys.length = 96 :=
  (Quic.InstallKeys.extent _).1

theorem update {x : Input} (h : Valid x) : Quic.NextRxKeys.Valid (upcoming x) := by
  refine ⟨h.1,size x .client,size x .server,?_⟩
  simp [upcoming,extent]

attribute [local irreducible] Quic.DeriveKeys.reference Quic.MessageHash.hashed Quic.ExpandLabel.reference
set_option maxHeartbeats 700000

theorem correct {x : Input} (h : Valid x) :
    (reference x).digest.length = 32 ∧ (reference x).client.length = 32 ∧
    (reference x).server.length = 32 ∧ (reference x).keys.length = 96 ∧
    (reference x).nextRx.length = 48 ∧
    (reference x).nextRx.drop 32 = ((reference x).keys.drop 32).take 16 ∧
    (reference x).flags = x.flags ||| 3 :=
  ⟨(Quic.DeriveSecret.sizes (request x .client)).1,size x .client,size x .server,extent x,
    Quic.NextRxKeys.length (update h),Quic.NextRxKeys.retained (upcoming x),rfl⟩

#print axioms correct
end Quic.AppKeys
