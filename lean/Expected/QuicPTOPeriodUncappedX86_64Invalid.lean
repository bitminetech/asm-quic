import Models.QuicPTOPeriodUncappedX86_64Invalid

namespace Quic.PTOPeriodUncapped.X86_64

/-- Fetched behavior restricted to an unknown packet-number space. -/
def ExpectedInvalidSpace : Prop :=
  ∀ base s readable writable executable, Entry base s readable writable executable →
    2 < (inputs s).space.toNat →
    ∃ t, Fetched base s (invalidTrace base s) t ∧ t.mem = referenceMemory s ∧ NormalReturn s t

end Quic.PTOPeriodUncapped.X86_64
