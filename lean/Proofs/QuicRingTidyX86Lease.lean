import Expected.QuicRingTidyX86Lease
import Proofs.QuicRingTidyLease
import Proofs.QuicRingTidyReference
import Proofs.QuicRingTidyX86

namespace Quic.RingTidy.X86_64

open X86

theorem observed_data_lease : ObservedDataLeaseExpected := by
  intro base s metadataExtent recordsExtent entry layout stack
  obtain ⟨events, after, fetched, returned, _, _, _, _, _, _, reads, writes, _⟩ :=
    trace_execution base s entry
  obtain ⟨_, _, _, _, _, bounded, _⟩ := scan_matches_reference (slotLive s)
    (capacity s).toNat (initialHead s).toNat (initialCount s).toNat layout.headBound
  have leases := data_lease s.regs.rdi s.regs.rsi metadataExtent recordsExtent
    (capacity s).toNat (initialHead s).toNat (initialCount s).toNat _ (some s.regs.rsp) layout bounded
  refine ⟨events, after, fetched, returned, ?_, writes.symm ▸ leases.2⟩
  rw [reads]
  exact leases.1

end Quic.RingTidy.X86_64
