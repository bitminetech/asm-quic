import Models.QuicCryptoUnackedARM64

namespace Quic.CryptoUnacked.ARM64

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (registered .linux))
def MacosExpected : Prop := Quic.Baseline.Equal (requirements (registered .macos))
def WindowsExpected : Prop := Quic.Baseline.Equal (requirements (registered .windows))

end Quic.CryptoUnacked.ARM64
