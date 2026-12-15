import Expected.QuicOnStreamResetARM64Targets
import Proofs.QuicOnStreamResetARM64Finish

namespace Quic.OnStreamReset.ARM64

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.OnStreamReset.ARM64
