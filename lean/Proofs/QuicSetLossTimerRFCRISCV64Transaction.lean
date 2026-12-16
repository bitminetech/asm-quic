import Expected.QuicSetLossTimerRFCRISCV64Transaction
import Proofs.QuicSetLossTimerRFCRISCV64Observed
import Proofs.QuicSetLossTimerRFCRISCV64Bytes

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem LinkedFetched.kept (run : LinkedFetched base s trace t) : Unchanged s t := by
  induction run with
  | timer h => exact h.kept
  | space _ _ _ h _ => exact h.2
  | period h _ => exact h.2
  | append _ _ first second => exact first.trans second

theorem timer_transaction_equal : TimerTransactionExpected := by
  intro base stack conn clock out cfg s pc sp con time entry lease stackLease permission
  obtain ⟨entered, ready, t, dispatch, exit, entryRun, middle, finish, link, stackRestored, status,
      registers, mem⟩ := timer_abi_equal base stack conn clock cfg s pc sp con time entry
  obtain ⟨body, run, schedule⟩ := dispatchScheduled middle
  have scheduled : TimerSchedule base (stack - 64) conn clock cfg
      ((entryTrace base (stack - 64) ++ body) ++ finishTrace base conn (stack - 64)) := ⟨body, schedule, rfl⟩
  have startFrame := entryFrame entry.prologue permission.scratch pc sp con time entryRun
  have bodyFrame := dispatchFrame permission.scratch.scratch (.step .start entryRun) middle
  have readyFrame : MemoryFrame stackLease s ready :=
    startFrame.trans bodyFrame
  have outPhysical : exit.physical = out := permission.timer entryRun middle exit
  rw [outPhysical] at mem
  refine ⟨_, ready, t, .append (.append (.timer entryRun) run) (.timer finish), scheduled,
    ?_, link, stackRestored, status, registers, readyFrame, mem, ?_, ?_⟩
  · intro event member
    obtain ⟨bounded, within⟩ := timer_access_equal _ _ _ _ _ _ scheduled event member
    exact ⟨bounded, within lease⟩
  · refine ⟨?_,?_⟩
    · intro i outside
      rw [mem, patchWord_outside _ _ _ _ (fun j bound eq => outside (.inr ⟨j, bound, eq⟩))]
      exact readyFrame.outside i (fun inside => outside (.inl inside))
    · intro i hi
      rw [mem]
      exact (RetainsRAM.patchWordRAM ready _ _) i (readyFrame.retains i hi)
  · intro i bound
    refine ⟨readyFrame.outside _ (permission.independent i bound), ?_⟩
    rw [mem]
    exact patchWord_byte _ _ _ _ bound

end Quic.SetLossTimer.RFC9002.RISCV64
