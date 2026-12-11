import Expected.QuicSetLossTimerRISCV64Coverage

namespace Quic.SetLossTimer.RISCV64

theorem coverage_equal : CoverageExpected := by unfold CoverageExpected; decide +kernel

end Quic.SetLossTimer.RISCV64
