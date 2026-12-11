import Expected.QuicSetLossTimerX86_64

namespace Quic.SetLossTimer.X86_64

set_option maxRecDepth 4000 in
theorem image_decodes : InstructionDecodeExpected := by
  unfold InstructionDecodeExpected
  decide +kernel

end Quic.SetLossTimer.X86_64
