import Reference.QuicDeriveSecret
import Proofs.QuicExpandLabelReference

namespace Quic.DeriveSecret

theorem permitted {x : Input} (h : Admitted x) : Quic.ExpandLabel.Admitted (expandInput x) :=
  ⟨h.1,h.2.1,by simp [expandInput,Quic.MessageHash.hashed],by change 32 ≤ 64;decide⟩

theorem sizes (x : Input) : (reference x).digest.length = 32 ∧ (reference x).secret.length = 32 :=
  ⟨by simp [reference,Quic.MessageHash.hashed],Quic.ExpandLabel.resultLength (expandInput x)⟩

end Quic.DeriveSecret
