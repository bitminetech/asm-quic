import Expected.QuicConnDeadlineARM64Targets
import Proofs.QuicConnDeadlineARM64Finish

namespace Quic.ConnDeadline.ARM64

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.ConnDeadline.ARM64
