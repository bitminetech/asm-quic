import Proofs.QuicRingTidyScope
import Expected.QuicRingTidyRVRegistered
import Proofs.QuicRingTidyRVBytes
import Proofs.QuicRingTidyRVLease

noncomputable section
namespace Quic.RingTidy.Registered

open Quic.Baseline

private theorem rvTiming : RVTiming := by
  intro left right retire cost a b eq
  obtain ⟨pre, scan, post, ls, rs, l, r, lp, rp, lscan, rscan, lend, rend, lpc, rpc⟩ :=
    RISCV64.trace_noninterference left right a b eq
  exact ⟨pre, scan, post, pre, scan, post, ls, rs, l, r, lp, rp, lscan, rscan, lend, rend,
    lpc, eq.2.2.2.1 ▸ rpc, rfl⟩

theorem linuxRV64_equal : LinuxRV64Expected :=
  assemble rv64 RISCV64.linked_full_execution RISCV64.byte_correspondence RISCV64.observed_data_lease
    RISCV64.trace_noninterference portable_disclosure rvTiming
    ⟨RISCV64.decode_image, by decide +kernel⟩

end Quic.RingTidy.Registered
