import Requirements.QuicPTOPeriodUncapped

namespace Quic.PTOPeriodUncapped

/-- Arithmetic equality between the checked machine-word calculation and RFC
duration. This statement has no ISA execution premise or conclusion. -/
def ExpectedArithmetic : Prop := ∀ w, checkedPeriod w = result w

end Quic.PTOPeriodUncapped
