import Requirements.QuicRxLimits

namespace Quic.RxLimits

def ReferenceExpected : Prop := rejectedStatePreserved ∧ acceptedCredit

end Quic.RxLimits
