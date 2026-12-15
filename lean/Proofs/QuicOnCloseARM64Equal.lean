import Expected.QuicOnCloseARM64Targets
import Proofs.QuicOnCloseARM64Finish

namespace Quic.OnClose.ARM64

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.OnClose.ARM64
