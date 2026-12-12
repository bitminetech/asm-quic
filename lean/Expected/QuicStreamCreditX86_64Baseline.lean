import Models.QuicStreamCreditX86_64

namespace Quic.StreamCredit.X86_64

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))

end Quic.StreamCredit.X86_64
