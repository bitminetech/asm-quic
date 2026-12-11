import Expected.QuicSetLossTimerRISCV64Schedule

noncomputable section

namespace Quic.SetLossTimer.RISCV64

def TimerTimingExpected : Prop :=
  ∀ base sp conn clock r trace, TimerSchedule base sp conn clock r trace → trace.length ≤ 360

end Quic.SetLossTimer.RISCV64
