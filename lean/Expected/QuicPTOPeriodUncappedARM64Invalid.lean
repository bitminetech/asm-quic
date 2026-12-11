import Models.QuicPTOPeriodUncappedARM64

namespace Quic.PTOPeriodUncapped.ARM64
open Arm64

/-- Fetched behavior restricted to an unknown packet-number space. -/
def ExpectedInvalidSpace : Prop :=
  ∀ base s, Entry base s → 2 < (inputs s).space.toNat →
    ∃ t, Fetched (program base) s
      [(addr base 0, some (ptr s 1, 8), none), (addr base 1, none, none),
       (addr base 2, none, none), (addr base 29, none, none), (addr base 30, none, none)] t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t

end Quic.PTOPeriodUncapped.ARM64
