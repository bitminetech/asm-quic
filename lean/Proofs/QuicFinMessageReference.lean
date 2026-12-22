import Reference.QuicFinMessage
import Proofs.QuicFinishedMacReference

namespace Quic.FinMessage

theorem sizes (x : Input) :
    (reference x).digest.length = 32 ∧ (reference x).message.length = 36 := by
  have h := Quic.FinishedMac.sizes x
  exact ⟨h.1,by simp [reference,header,h.2]⟩

theorem body (x : Input) :
    (reference x).message.drop 4 = (Quic.FinishedMac.reference x).mac := by
  simp [reference,header]

end Quic.FinMessage

#print axioms Quic.FinMessage.sizes
#print axioms Quic.FinMessage.body
