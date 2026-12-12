import Models.QuicCryptoUnackedX86_64

namespace Quic.CryptoUnacked.X86_64

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))

end Quic.CryptoUnacked.X86_64
