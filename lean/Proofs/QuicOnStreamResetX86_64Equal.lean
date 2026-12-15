import Expected.QuicOnStreamResetX86_64Targets
import Proofs.QuicOnStreamResetX86_64Finish

namespace Quic.OnStreamReset.X86_64

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.OnStreamReset.X86_64
