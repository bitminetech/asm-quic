import Expected.QuicSetLossTimerRFCX86_64Schedule
import Proofs.QuicSetLossTimerRFCX86_64Observation

namespace Quic.SetLossTimer.RFC9002.X86_64

theorem schedule_equal : ScheduleExpected := by
  intro base s r w x entry
  obtain ⟨trace, t, fetched, timing, pc, live, sp, status, conn, bp, r12, r13, ambient, deadline, frame,
    ⟨before, ordered, bound⟩, txn, schedule⟩ := execution_with_order base s r w x entry
  obtain ⟨extra, width⟩ := observation_equal base s trace t fetched
  have bodyEq : before = bodySchedule base s := by
    have eq : before ++ terminalTrace base s = bodySchedule base s ++ terminalTrace base s :=
      ordered.symm.trans schedule
    exact List.append_cancel_right eq
  exact ⟨t, schedule ▸ fetched, bodyEq ▸ bound, schedule ▸ timing, pc, live, sp, status, conn, bp,
    r12, r13, extra, ambient, deadline, frame, schedule ▸ width, txn⟩

end Quic.SetLossTimer.RFC9002.X86_64
