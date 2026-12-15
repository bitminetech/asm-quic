import Expected.QuicSetLossTimerRFCRISCV64Schedule

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

def TimerTimingExpected : Prop :=
  ∀ base sp conn clock r trace, TimerSchedule base sp conn clock r trace → trace.length ≤ 390

end Quic.SetLossTimer.RFC9002.RISCV64
