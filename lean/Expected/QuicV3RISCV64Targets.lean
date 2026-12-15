import Expected.QuicV3RISCV64

namespace Quic.V3.RVBody

def LinuxExpected : Prop := Quic.Baseline.Equal (requirements (model))

end Quic.V3.RVBody
