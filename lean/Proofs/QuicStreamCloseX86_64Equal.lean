import Expected.QuicStreamCloseX86_64Targets
import Proofs.QuicStreamCloseX86_64Finish

namespace Quic.StreamClose.X86_64

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.StreamClose.X86_64
