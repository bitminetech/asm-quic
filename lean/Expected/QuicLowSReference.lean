import Requirements.QuicLowS

namespace Quic.LowS

/-- The adapter computes the same unsigned scalar as the independent requirements. -/
def ReferenceExpected : Prop :=
  ∀ s : Nat, (normalize s).map Fin.val = required s

end Quic.LowS
