import Models.QuicAppPendingRISCV64Baseline

namespace Quic.Expected.AppPending.RISCV64

def LinuxExpected : Prop := Quic.Baseline.Equal (Baseline.requirements registered)

end Quic.Expected.AppPending.RISCV64
