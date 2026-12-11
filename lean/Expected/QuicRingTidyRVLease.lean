import Expected.QuicRingTidyRVTrace
import Expected.QuicRingTidyLease

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM

def ObservedDataLeaseExpected : Prop :=
  ∀ (c : Call) (metadataExtent recordsExtent : Nat), FullEntry c →
    Layout c.metadata.toNat c.records.toNat metadataExtent recordsExtent
      c.capacity.toNat c.head.toNat c.count.toNat →
    ∃ afterScan after,
      Fetched c.base executePrefix (prefixEvents c) c.entry c.prefix ∧
      Fetched c.base executeScan c.scanEvents c.prefix afterScan ∧
      Fetched c.base executeSuffix (suffixEvents c) afterScan after ∧
      after.regs.get? .PC = some c.target ∧
      let events := prefixEvents c ++ c.scanEvents ++ suffixEvents c
      (∀ e ∈ events.filterMap (·.2.2.1),
        ReadWithin c.metadata c.records metadataExtent recordsExtent none e) ∧
      WritesWithin c.metadata metadataExtent (events.filterMap (·.2.2.2))

end Quic.RingTidy.RISCV64
