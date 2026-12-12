import Requirements.QuicExtUnderstood

namespace Quic.ExtUnderstood

def ReferenceExpected : Prop :=
  ∀ oid, reference oid = (0, if oid ∈ allowedOids then 1 else 0)

end Quic.ExtUnderstood
