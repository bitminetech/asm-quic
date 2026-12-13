import Models.QuicRecvPNARM64

namespace Quic.RecvPN.ARM64

def LinuxExpected : Prop := Baseline.Equal (requirements (model .linux))
def MacosExpected : Prop := Baseline.Equal (requirements (model .macos))
def WindowsExpected : Prop := Baseline.Equal (requirements (model .windows))

end Quic.RecvPN.ARM64
