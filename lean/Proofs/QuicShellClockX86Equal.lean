import Proofs.QuicShellClockX86Linux
import Proofs.QuicShellClockX86Mac
import Proofs.QuicShellClockX86Windows

namespace Quic.ShellTime.X86_64.ClockProof

theorem clock_linux_equal : LinuxExpected := Quic.ShellTime.X86_64.linux_equal

theorem clock_macos_equal : MacosExpected := Quic.ShellTime.X86_64.macos_equal

theorem clock_windows_equal : WindowsExpected := Quic.ShellTime.X86_64.windows_equal

end Quic.ShellTime.X86_64.ClockProof
