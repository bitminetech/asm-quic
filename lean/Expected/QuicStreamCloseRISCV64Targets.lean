import Expected.QuicStreamCloseRISCV64

namespace Quic.StreamClose.RVBody

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (model))

end Quic.StreamClose.RVBody
