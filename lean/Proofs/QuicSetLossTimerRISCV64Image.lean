import Expected.QuicSetLossTimerRISCV64

namespace Quic.SetLossTimer.RISCV64

set_option maxRecDepth 8192 in
theorem instruction_widths : InstructionWidthsExpected := by
  unfold InstructionWidthsExpected
  decide

end Quic.SetLossTimer.RISCV64
