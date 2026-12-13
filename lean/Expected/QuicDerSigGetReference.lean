import Reference.QuicDerSigGet

namespace Quic.DerSigGet

open EthLib.Base.ByteOrder (ofBE)

def AcceptedAgrees : Prop :=
  ∀ {bytes r s : List UInt8}, read bytes = ⟨true, some r, some s⟩ →
    ethlibDecode bytes = some (ofBE r, ofBE s)

def EthlibAccepted : Prop :=
  ∀ {bytes : List UInt8} {r s : Nat}, ethlibDecode bytes = some (r, s) →
    ∃ rBytes sBytes : List UInt8, read bytes = ⟨true, some rBytes, some sBytes⟩ ∧
      ofBE rBytes = r ∧ ofBE sBytes = s

end Quic.DerSigGet
