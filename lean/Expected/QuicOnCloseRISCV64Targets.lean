import Expected.QuicOnCloseRISCV64Baseline

namespace Quic.OnClose.RVBody

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (model))

end Quic.OnClose.RVBody
