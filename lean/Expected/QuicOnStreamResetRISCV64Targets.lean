import Expected.QuicOnStreamResetRISCV64

namespace Quic.OnStreamReset.RVBody

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (model))

end Quic.OnStreamReset.RVBody
