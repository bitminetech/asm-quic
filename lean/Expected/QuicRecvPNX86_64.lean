import Models.QuicRecvPNX86_64

namespace Quic.RecvPN.X86_64

def LinuxExpected : Prop := Baseline.Equal (requirements (model .linux))
def MacosExpected : Prop := Baseline.Equal (requirements (model .macos))
def WindowsExpected : Prop := Baseline.Equal (requirements (model .windows))

end Quic.RecvPN.X86_64
