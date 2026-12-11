import Expected.QuicTPIntRISCV64Call

namespace Quic.TPInt.RISCV64
open Quic.RISCV64.LinuxRAM

structure PublicLeaves (p q : CallPlan) : Prop where
  width : Quic.Vlen.RISCV64.PublicEquivalent p.width q.width
  writer : ∀ i : Fin 3, Quic.Vput.RISCV64.PublicEquivalent (p.stage i).leaf (q.stage i).leaf

def NestedTraceExpected : Prop :=
  ∀ (s t : RAMMachine) (base : Address) p q, CallEntry s base p → CallEntry t base q →
    PublicLeaves p q →
    Quic.Vlen.RISCV64.observations p.width = Quic.Vlen.RISCV64.observations q.width ∧
    ∀ i : Fin 3, Quic.Vput.RISCV64.observations (p.stage i).leaf =
      Quic.Vput.RISCV64.observations (q.stage i).leaf

end Quic.TPInt.RISCV64
