import Expected.QuicStreamCloseARM64Targets
import Proofs.QuicStreamCloseARM64Finish

namespace Quic.StreamClose.ARM64

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.StreamClose.ARM64
