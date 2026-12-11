import Models.QuicPTOPeriodUncappedRISCV64Invalid

noncomputable section
namespace Quic.PTOPeriodUncapped.RISCV64

/-- Fetched behavior restricted to an unknown packet-number space. -/
def ExpectedInvalidSpace : Prop :=
  ∀ c : Context, 2 < (inputs c).space.toNat →
    ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ t.mem = referenceMemory c ∧ NormalReturn c t

end Quic.PTOPeriodUncapped.RISCV64
