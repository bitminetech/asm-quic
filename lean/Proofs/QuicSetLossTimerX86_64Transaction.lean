import Expected.QuicSetLossTimerX86_64Transaction
import Proofs.QuicSetLossTimerX86_64Observation

namespace Quic.SetLossTimer.X86_64
open X86
open Quic.PTOPeriod (Event apart)
open Quic.CloseTimer.X86_64 (subApart)

private theorem aside (span : apart p m q n) (i : Nat) (bound : i < m) :
    apart (p + BitVec.ofNat 64 i) 1 q n := by
  simpa only [BitVec.add_zero] using subApart span (i := i) (j := 0) (m := 1) (n := n) (by omega) (by omega)

theorem timer_transaction_equal : TimerTransactionExpected := by
  intro base s r w x e lease
  obtain ⟨trace, t, ran, _, pc, live, sp, status, rbx, rbp, r12, r13, ambient, deadline, frame,
    ⟨before, ordered, limit⟩, prior, committed, priorFrame⟩ := execution_with_order base s r w x e
  obtain ⟨extra, widths⟩ := observation_equal base s trace t ran
  refine ⟨before, prior, t, ordered ▸ ran, limit, committed, deadline, pc, live, sp, status,
    rbx, rbp, r12, r13, extra, ambient, ordered ▸ widths, priorFrame, frame, ?_, ?_⟩
  · intro i bound
    apply priorFrame
    have timerStackApart : apart (s.regs.rdi + lossTimerOffset) 8 (timerStack s) 64 := by
      simpa only [lossTimerOffset, BitVec.add_zero] using subApart e.connFrame
        (i := 2304) (j := 0) (m := 8) (n := 64) (by decide) (by decide)
    exact aside timerStackApart i bound
  · intro i bound
    apply frame
    · exact aside e.clockFrame i bound
    · have timerClock : apart (s.regs.rdi + lossTimerOffset) 8 s.regs.rsi 8 := by
        simpa only [lossTimerOffset, BitVec.add_zero] using subApart lease.separate
          (i := 2304) (j := 0) (m := 8) (n := 8) (by decide) (by decide)
      exact aside (Quic.CloseTimer.X86_64.apartSymm timerClock) i bound

end Quic.SetLossTimer.X86_64
