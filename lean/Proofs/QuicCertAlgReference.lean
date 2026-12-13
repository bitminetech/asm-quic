import Expected.QuicCertAlgReference

namespace Quic.CertAlg

open EthLib.Networking.Libp2p.Tls

private theorem recognizedP256 : reference p256Content = (0, 1) := by decide
private theorem recognizedEd : reference edContent = (0, 2) := by decide

private theorem byData {a b : ByteArray} (eq : a.data = b.data) : a = b := by
  cases a
  cases b
  exact congrArg ByteArray.mk eq

theorem reference_correct : ReferenceExpected := by
  intro bytes
  by_cases hp : bytes = p256Content
  · subst bytes
    simpa [requiredKind] using recognizedP256
  by_cases he : bytes = edContent
  · subst bytes
    simpa [requiredKind, hp] using recognizedEd
  simp only [requiredKind, hp, he, if_false]
  unfold reference
  split
  · rfl
  · rename_i oid parameters _
    split
    · rename_i h
      rcases h with ⟨_, encoding⟩
      have unequal : oid.data ≠ ecdsaSha256Oid.data := by
        intro eq
        exact hp (encoding.trans (congrArg oidContent (byData eq) |>.trans (by decide)))
      have unequalEd : oid.data ≠ ed25519Oid.data := by
        intro eq
        exact he (encoding.trans (congrArg oidContent (byData eq) |>.trans (by decide)))
      simp [unequal, unequalEd]
    · rfl

end Quic.CertAlg
