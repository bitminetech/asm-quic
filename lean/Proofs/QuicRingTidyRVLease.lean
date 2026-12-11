import Expected.QuicRingTidyRVLease
import Proofs.QuicRingTidyRVFull
import Proofs.QuicRingTidyLease

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM

private theorem scan_reads (base records : Address) (active : Nat → Bool)
    (capacity head count : Nat) :
    (scanEvents base records active capacity head count).filterMap (·.2.2.1) =
    (scan active capacity head count).2.2.map
      (fun i => ((BitVec.ofNat 64 i <<< 7) + records + 16, 8)) := by
  induction count generalizing head with
  | zero => rfl
  | succ count ih =>
    cases live : active head
    · have retire (wraps : Bool) : (retireEvents base wraps).filterMap (·.2.2.1) = [] := by
        cases wraps <;> rfl
      simp only [scanEvents, scan, live, Bool.false_eq_true, if_false, List.filterMap_append, retire,
        List.nil_append, ih, List.map_cons]
      rfl
    · simp only [scanEvents, scan, live, if_true, List.append_nil]
      rfl

private theorem scan_writes (base records : Address) (active : Nat → Bool)
    (capacity head count : Nat) :
    (scanEvents base records active capacity head count).filterMap (·.2.2.2) = [] := by
  induction count generalizing head with
  | zero => rfl
  | succ count ih =>
    cases live : active head
    · have retire (wraps : Bool) : (retireEvents base wraps).filterMap (·.2.2.2) = [] := by
        cases wraps <;> rfl
      simp only [scanEvents, live, Bool.false_eq_true, if_false, List.filterMap_append, retire,
        List.nil_append, ih]
      rfl
    · simp only [scanEvents, live, if_true, List.append_nil]
      rfl

theorem observed_data_lease : ObservedDataLeaseExpected := by
  intro c metadataExtent recordsExtent entry layout
  obtain ⟨_, afterScan, after, _, pre, loop, post, returned⟩ := trace_execution c entry
  obtain ⟨_, _, _, _, _, bounded, _⟩ := scan_matches_reference (mappedLive c.mapping c.records)
    c.capacity.toNat c.head.toNat c.count.toNat layout.headBound
  have leases := data_lease c.metadata c.records metadataExtent recordsExtent
    c.capacity.toNat c.head.toNat c.count.toNat _ none layout bounded
  refine ⟨afterScan, after, pre, loop, post, returned, ?_, ?_⟩
  · simp only [Call.scanEvents, List.filterMap_append, scan_reads]
    have prefixData : (prefixEvents c).filterMap (·.2.2.1) =
        [(c.metadata, 8), (c.metadata + 8, 8), (c.metadata + 16, 8)] := by
      simp [prefixEvents, event, List.filterMap]
    rw [prefixData]
    exact leases.1
  · simp only [Call.scanEvents, List.filterMap_append, scan_writes]
    exact leases.2

end Quic.RingTidy.RISCV64
