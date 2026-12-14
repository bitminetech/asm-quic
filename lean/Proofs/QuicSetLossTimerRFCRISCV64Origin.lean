import Expected.QuicSetLossTimerRFCRISCV64Origin
import Proofs.QuicSetLossTimerRFCRISCV64DataRead
import Proofs.QuicSetLossTimerRFCRISCV64CommitBlock

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem origin_equal : OriginExpected := by
  intro mapping base sp space clock period s fallback clockStatus originStatus clockMode originMode
    address origin pointer target atPC atSP atSpace atPeriod clockWord clockRead originRead
  have fetched : Fetched base s (originTrace base sp space clock fallback) target := by
    cases fallback
    · have step := data_read_equal mapping base space s 7 originStatus originMode
      simp only [loadSite, loadPointer, BitVec.add_assoc] at step
      obtain ⟨_, trace, rfl⟩ := step atPC atSpace originRead.fetch.aligned originRead.fetch.compressed
        originRead.noLanding originRead.fetch.fetched originRead.effective originRead.mstatus
        originRead.unprivileged originRead.user originRead.translated originRead.ram originRead.aligned
      exact trace
    · have spillGrant := clockRead rfl
      have spill : Fetched base s [(atOffset base 302, some (sp + 40, 8), none)] pointer := by
        have step := data_read_equal mapping base sp s 11 clockStatus clockMode
        simp only [loadSite, loadPointer, BitVec.add_assoc] at step
        obtain ⟨_, trace, rfl⟩ := step atPC atSP spillGrant.fetch.aligned spillGrant.fetch.compressed
          spillGrant.noLanding spillGrant.fetch.fetched spillGrant.effective spillGrant.mstatus
          spillGrant.unprivileged spillGrant.user spillGrant.translated spillGrant.ram spillGrant.aligned
        change Fetched base s [(atOffset base 302, some (sp + 40, 8), none)]
          (registerAt s base 304 .x5 (mappedBytes mapping (sp + 40) 8)) at trace
        rw [clockWord rfl] at trace
        exact trace
      have loadClock : Fetched base pointer [(atOffset base 304, some (clock, 8), none)] target := by
        have addZero : clock + BitVec.ofNat 64 0 = clock := BitVec.add_zero clock
        have step := data_read_equal mapping base clock pointer 12 originStatus originMode
        simp only [loadSite, loadPointer, BitVec.add_assoc, addZero] at step
        have atClock : pointer.regs.get? .x5 = some clock := by
          simp (disch := decide) only [pointer, registerAt, setPC, read_put_other, read_put]
        obtain ⟨_, trace, rfl⟩ := step (read_put _ _ _) atClock originRead.fetch.aligned
          originRead.fetch.compressed originRead.noLanding originRead.fetch.fetched originRead.effective
          originRead.mstatus originRead.unprivileged originRead.user originRead.translated originRead.ram
          originRead.aligned
        exact trace
      exact spill.append loadClock
  refine ⟨fetched, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals cases fallback <;>
    simp (disch := decide) only [target, pointer, Bool.false_eq_true, if_true, if_false,
      registerAt, setPC, stageAt, read_put, read_put_other, atSP, atSpace, atPeriod] <;> rfl

end Quic.SetLossTimer.RFC9002.RISCV64
