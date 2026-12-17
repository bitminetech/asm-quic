import Proofs.QuicShellWaitX86Linux
import Proofs.QuicShellWaitX86Macos
import Proofs.QuicShellWaitX86Windows

namespace Quic.ShellTime.X86_64.WaitProof

theorem wait_linux_equal : LinuxExpected := linux_equal

theorem wait_macos_equal : MacosExpected := macos_equal

theorem wait_windows_equal : WindowsExpected := windows_equal

end Quic.ShellTime.X86_64.WaitProof
