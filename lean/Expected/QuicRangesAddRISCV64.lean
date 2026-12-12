import Models.QuicRangesAddRISCV64

namespace Quic.RangesAdd.RISCV64

open Quic.Baseline Quic.RangesAdd.Registered

noncomputable def LinuxExpected : Prop := Equal (requirements registered)

end Quic.RangesAdd.RISCV64
