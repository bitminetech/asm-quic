import Expected.QuicCheckEventRISCV64

namespace Quic.CheckEvent.RVBody

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (model))

end Quic.CheckEvent.RVBody
