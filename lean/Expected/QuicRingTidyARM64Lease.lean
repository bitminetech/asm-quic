import Expected.QuicRingTidyARM64Trace
import Expected.QuicRingTidyLease

namespace Quic.RingTidy.ARM64

open Arm64

def ObservedDataLeaseExpected : Prop :=
  ∀ (base : Word) (s : State) (metadataExtent recordsExtent : Nat),
    ExecutionEntry base s →
    Layout (metadata s).toNat (records s).toNat metadataExtent recordsExtent
      (word s 0).toNat (word s 8).toNat (word s 16).toNat →
    ∃ events t, Fetched (program base) events s t ∧ t.pc = reg s 30 ∧
      (∀ e ∈ events.filterMap (·.2.1),
        ReadWithin (metadata s) (records s) metadataExtent recordsExtent none e) ∧
      WritesWithin (metadata s) metadataExtent (events.filterMap (·.2.2))

end Quic.RingTidy.ARM64
