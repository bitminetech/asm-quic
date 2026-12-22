import Reference.QuicHandshakeKeys
import Proofs.QuicDeriveSecretReference
import Proofs.QuicInstallKeysReference
import Proofs.QuicHkdfExtractReference

namespace Quic.HandshakeKeys

theorem labelLength (d : Side) : d.label.length = 12 := by cases d <;> decide +kernel

theorem handshakeLength (x : Input) : (handshake x).length = 32 :=
  Quic.HkdfExtract.result_length _ _

theorem admitted {x : Input} (h : Valid x) (d : Side) : Quic.DeriveSecret.Admitted (request x d) :=
  ⟨handshakeLength x,by change d.label.length ≤ 32;rw [labelLength];decide,h.2.2⟩

theorem size (x : Input) (d : Side) : (traffic x d).length = 32 :=
  (Quic.DeriveSecret.sizes (request x d)).2

theorem installation {x : Input} (h : Valid x) : Quic.InstallKeys.Valid (install x) :=
  ⟨h.1,size x .client,size x .server⟩

theorem extent (x : Input) : (current x).keys.length = 96 :=
  (Quic.InstallKeys.extent _).1

theorem expand (x : Input) : Quic.ExpandLabel.Admitted (expansion x) :=
  ⟨handshakeLength x,by change derivedLabel.length ≤ 32; decide +kernel,
    by change emptyHash.length ≤ 32; decide +kernel,by change 32 ≤ 64; decide⟩

theorem seedLength (x : Input) : (seed x).length = 32 :=
  Quic.ExpandLabel.resultLength (expansion x)

theorem correct (x : Input) :
    (reference x).secret.length = 32 ∧ (reference x).digest.length = 32 ∧
    (reference x).client.length = 32 ∧ (reference x).server.length = 32 ∧
    (reference x).keys.length = 96 ∧ (reference x).master.length = 32 ∧
    (reference x).flags = x.flags ||| 3 :=
  ⟨handshakeLength x,(Quic.DeriveSecret.sizes (request x .client)).1,
    size x .client,size x .server,extent x,Quic.HkdfExtract.result_length _ _,rfl⟩

#print axioms correct
end Quic.HandshakeKeys
