import Models.QuicAppPendingX86_64Baseline

namespace Quic.Expected.AppPending.X86_64

def LinuxExpected : Prop := Quic.Baseline.Equal (Baseline.requirements (registered .linux))
def MacosExpected : Prop := Quic.Baseline.Equal (Baseline.requirements (registered .macos))
def WindowsExpected : Prop := Quic.Baseline.Equal (Baseline.requirements (registered .windows))

end Quic.Expected.AppPending.X86_64
