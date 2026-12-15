import Expected.QuicConnDeadlineX86_64Targets
import Proofs.QuicConnDeadlineX86_64Finish

namespace Quic.ConnDeadline.X86_64

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.ConnDeadline.X86_64
