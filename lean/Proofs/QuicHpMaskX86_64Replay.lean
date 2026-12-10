import Expected.QuicHpMaskX86_64Replay
import Proofs.QuicHpMaskX86_64Call

namespace Quic.HpMask.X86_64
open X86

private theorem noStopClear (op : Instr) (s : Cpu) (endLive : (step op s).ms = none) : s.ms = none := by
  cases current : s.ms with
  | none => rfl
  | some status =>
    have h : s.stopped = true := by simp [Cpu.stopped, current]
    unfold step at endLive
    rw [if_pos h, current] at endLive
    contradiction

private theorem seqLives (instructions : List Instr) (s : Cpu)
    (endLive : (runSequence instructions s).ms = none) : s.ms = none := by
  induction instructions generalizing s with
  | nil => exact endLive
  | cons first rest ih =>
    exact noStopClear first s (ih (step first s) endLive)

private theorem replaySequence (profile : Profile) (base : Val) (instructions : List Instr) (s : Cpu)
    (endLive : (runSequence instructions s).ms = none)
    (loaded : SequenceLoaded profile base instructions s) :
    Replay profile base s instructions.length (runSequence instructions s) := by
  induction instructions generalizing s with
  | nil => exact Replay.done s
  | cons first rest ih =>
    have currentLive := seqLives (first :: rest) s endLive
    have firstLoaded : fetch profile base s = some first := loaded ⟨0, by simp⟩
    have restLoaded : SequenceLoaded profile base rest (step first s) := by
      intro i
      have current := loaded ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      exact current
    exact Replay.step currentLive firstLoaded (ih (step first s) endLive restLoaded)

private theorem finishSequence (s : Cpu) : runSequence (finishing s) s = finish s := by
  by_cases ok : s.regs.rax = 0#64
  · simp only [finishing, ok, if_true, runSequence, List.foldl_append, finish, commitMask]
    rfl
  · simp only [finishing, ok, if_false, runSequence, List.foldl_append, finish, commitMask]
    rfl

theorem setup_fetched : FetchedSetupExpected := by
  intro profile base s live install
  have stages : runSequence staging s = setup s := rfl
  have ready : (runSequence staging s).ms = none := by
    rw [stages]
    exact (setup_registers s live).2.2.2.2.2.2.2.1
  exact stages ▸ replaySequence profile base staging s ready install

theorem finish_fetched : FetchedFinishExpected := by
  intro profile base s live canonicalBranch canonicalReturn install
  have committed := (commit_mask s live canonicalBranch).2.2.2.1
  have done := (restore_effect (commitMask s) committed canonicalReturn).2.2.2.1
  have liveEnd : (runSequence (finishing s) s).ms = none := by
    rw [finishSequence]
    exact done
  exact finishSequence s ▸ replaySequence profile base (finishing s) s liveEnd install

end Quic.HpMask.X86_64
