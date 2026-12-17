import Proofs.QuicShellClockARM64Linux
import Proofs.QuicShellClockARM64Mac
import Proofs.QuicShellClockARM64Windows

namespace Quic.ShellTime.ARM64.ClockProof

theorem clock_linux_equal : LinuxExpected := Quic.ShellTime.ARM64.linux_equal

theorem clock_macos_equal : MacosExpected := Quic.ShellTime.ARM64.macos_equal

theorem clock_windows_equal : WindowsExpected := Quic.ShellTime.ARM64.windows_equal

end Quic.ShellTime.ARM64.ClockProof
