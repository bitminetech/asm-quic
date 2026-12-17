import Proofs.QuicShellWaitARM64Linux
import Proofs.QuicShellWaitARM64Macos
import Proofs.QuicShellWaitARM64Windows

namespace Quic.ShellTime.ARM64.WaitProof

theorem wait_linux_equal : LinuxExpected := linux_equal

theorem wait_macos_equal : MacosExpected := macos_equal

theorem wait_windows_equal : WindowsExpected := windows_equal

end Quic.ShellTime.ARM64.WaitProof
