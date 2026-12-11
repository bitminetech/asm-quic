import Models.QuicPTOPeriodUncappedRISCV64Full

noncomputable section
namespace Quic.PTOPeriodUncapped.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def varianceTrace (c : FullContext) : List Event :=
  let pc := relativeAddress c.p.base
  [(pc 0, some (c.p.spacePtr, 8), none), (pc 2, none, none), (pc 4, none, none), (pc 8, none, none),
   (pc 12, some (c.p.conn + varianceOffset, 8), none), (pc 16, none, none),
   (pc 20, none, none), (pc 96, none, none), (pc 98, none, none)]

/-- The nine fetched instructions rejecting an overflowing variance in a valid space. -/
def ExpectedVariance : Prop :=
  ∀ c : FullContext, (inputs c.toContext).space.toNat ≤ 2 →
    (inputs c.toContext).variance >>> (62 : Nat) ≠ 0 →
    ∃ t, FetchedFull c.p.base c.p.entry (varianceTrace c) t ∧ t.mem = c.p.entry.mem ∧
      FullReturn c t ∧ (varianceTrace c).length = 9

end Quic.PTOPeriodUncapped.RISCV64
