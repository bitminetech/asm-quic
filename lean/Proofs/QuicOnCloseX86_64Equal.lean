import Expected.QuicOnCloseX86_64Targets
import Proofs.QuicOnCloseX86_64Finish

namespace Quic.OnClose.X86_64

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.OnClose.X86_64
