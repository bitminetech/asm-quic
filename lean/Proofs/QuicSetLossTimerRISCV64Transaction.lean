import Expected.QuicSetLossTimerRISCV64Transaction
import Proofs.QuicSetLossTimerRISCV64Observed
import Proofs.QuicSetLossTimerRISCV64Bytes

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

theorem timer_transaction_equal : TimerTransactionExpected := by
  intro base stack conn clock out r s pc sp con time entry lease stackLease permission
  obtain ⟨entered, ready, t, dispatch, exit, entryRun, middle, finish, link, stackRestored, status,
      registers, mem⟩ := timer_abi_equal base stack conn clock r s pc sp con time entry
  obtain ⟨body, run, schedule⟩ := dispatchScheduled middle
  have scheduled : TimerSchedule base (stack - 64) conn clock r
      ((entryTrace base (stack - 64) ++ body) ++ finishTrace base conn (stack - 64)) := ⟨body, schedule, rfl⟩
  have scratch : ScratchWrites (stack - 64) stackLease := by
    intro state address physical member ordinary
    apply permission.scratch.ordinary state address physical _ ordinary
    simp at member
    rcases member with rfl | rfl <;> simp
  have startFrame := entryFrame entry.prologue permission.scratch pc sp con time entryRun
  have bodyFrame := dispatchFrame scratch middle
  have readyFrame : MemoryFrame stackLease s ready :=
    fun i outside => (bodyFrame i outside).trans (startFrame i outside)
  have outPhysical : exit.physical = out := permission.timer _ _ exit.cache.2.2.2.2.2.2.2.2.2.1
  rw [outPhysical] at mem
  refine ⟨_, ready, t, .append (.append (.timer entryRun) run) (.timer finish), scheduled,
    ?_, link, stackRestored, status, registers, readyFrame, mem, ?_, ?_⟩
  · intro event member
    obtain ⟨bounded, within⟩ := timer_access_equal _ _ _ _ _ _ scheduled event member
    exact ⟨bounded, within lease⟩
  · intro i outside
    rw [mem, patchWord_outside _ _ _ _ (fun j bound eq => outside (.inr ⟨j, bound, eq⟩))]
    exact readyFrame i (fun inside => outside (.inl inside))
  · intro i bound
    refine ⟨readyFrame _ (permission.independent i bound), ?_⟩
    rw [mem]
    exact patchWord_byte _ _ _ _ bound

end Quic.SetLossTimer.RISCV64
