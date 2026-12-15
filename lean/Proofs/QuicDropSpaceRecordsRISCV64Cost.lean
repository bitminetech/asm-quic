import Expected.QuicDropSpaceRecordsRISCV64Baseline

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false


theorem turnBound (k : Public) (i : Nat) : (visit k i).length ≤ 96 := by
  simp only [visit,choose,debit]
  repeat (any_goals split)
  all_goals simp [guardRows,lookupRows,recordTrace,probeRows,selectRows,clearRows,subRows,storeRows]

open Quic.RingTidy.RISCV64 in
theorem scanBound (base p : Address) (live : Nat → Bool)
    (capacity head n : Nat) : (scanEvents base p live capacity head n).length ≤ 14*n + 2 := by
  induction n generalizing head with
  | zero => simp [scanEvents]
  | succ n ih =>
    have := ih (RingTidy.advanceHead capacity head)
    simp only [scanEvents,retireEvents]
    repeat (any_goals split)
    all_goals simp [probeEvents] <;> omega

theorem exitBound (k : Public) : (lastRows k ++ restores k).length ≤ 88 + 32*k.r.count := by
  have := scanBound (k.b.base-48#64) (Registered.offset k.b.state k.r.records)
    (Registered.active k) k.r.capacity k.r.head k.r.count
  unfold lastRows
  split <;> simp [guardRows,spaceRows,zeroRows,tidyRows,tidyTrace,restores,project,spaceTrace] <;> omega

end Quic.DropSpaceRecords.RISCV64
