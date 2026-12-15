import Expected.QuicOnStreamResetX86_64

namespace Quic.OnStreamReset.X86_64

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (model .linux))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (model .windows))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (model .macos))

end Quic.OnStreamReset.X86_64
