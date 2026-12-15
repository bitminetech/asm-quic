import Expected.QuicSetLossTimerRFCRISCV64Observed
import Proofs.QuicSetLossTimerRFCRISCV64ABI
import Proofs.QuicSetLossTimerRFCRISCV64Access
import Proofs.QuicSetLossTimerRFCRISCV64Schedule

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem timer_observed_equal : TimerObservedExpected := by
  intro base stack conn clock cfg s pc sp con time entry lease
  obtain ⟨entered, ready, t, dispatch, exit, entryRun, middle, finish, link, stackRestored, status,
      registers, mem⟩ := timer_abi_equal base stack conn clock cfg s pc sp con time entry
  obtain ⟨body, run, schedule⟩ := dispatchScheduled middle
  have scheduled : TimerSchedule base (stack - 64) conn clock cfg
      ((entryTrace base (stack - 64) ++ body) ++ finishTrace base conn (stack - 64)) := ⟨body, schedule, rfl⟩
  refine ⟨_, t, exit.physical, .append (.append (.timer entryRun) run) (.timer finish), scheduled,
    ?_, link, stackRestored, status, registers, ?_⟩
  · intro event member
    obtain ⟨bounded, within⟩ := timer_access_equal _ _ _ _ _ _ scheduled event member
    exact ⟨bounded, within lease⟩
  · intro i bound
    rw [mem]
    exact patchWord_byte _ _ _ _ bound

end Quic.SetLossTimer.RFC9002.RISCV64
