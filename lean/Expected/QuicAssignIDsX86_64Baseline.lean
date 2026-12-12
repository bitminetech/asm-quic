import Models.QuicAssignIDsX86_64

namespace Quic.AssignIDs.X86_64

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))

end Quic.AssignIDs.X86_64
