import Reference.QuicDeriveKeys
import Proofs.QuicExpandLabelReference

namespace Quic.DeriveKeys

theorem admitted {secret : List UInt8} (h : secret.length = 32) (p : Part) :
    Quic.ExpandLabel.Admitted (request secret p) := by
  refine ⟨h,?_,by change 0 ≤ 32; decide,?_⟩
  · change p.label.length ≤ 32
    cases p <;> decide
  · change p.length ≤ 64
    cases p <;> decide

theorem size (secret : List UInt8) (p : Part) :
    (derive secret p).length = p.length :=
  Quic.ExpandLabel.resultLength (request secret p)

theorem length (secret : List UInt8) : (reference secret).length = 48 := by
  simp [reference,size,Part.length]

theorem labelBytes (p : Part) :
    (labels.drop p.literal).take p.label.length = p.label := by
  cases p <;> decide

theorem labelsLength : labels.length = 22 := by decide

#print axioms length

end Quic.DeriveKeys
