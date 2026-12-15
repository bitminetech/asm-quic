import Expected.QuicLookupX86_64Targets
import Proofs.QuicLookupX86_64Finish

namespace Quic.Lookup.X86_64

theorem conn_linux_equal : ConnLinuxExpected := equal .linux .connection
theorem conn_windows_equal : ConnWindowsExpected := equal .windows .connection
theorem conn_macos_equal : ConnMacosExpected := equal .macos .connection
theorem stream_linux_equal : StreamLinuxExpected := equal .linux .stream
theorem stream_windows_equal : StreamWindowsExpected := equal .windows .stream
theorem stream_macos_equal : StreamMacosExpected := equal .macos .stream

end Quic.Lookup.X86_64
