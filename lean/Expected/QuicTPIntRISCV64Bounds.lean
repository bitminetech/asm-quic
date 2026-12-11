import Expected.QuicTPIntRISCV64Call

namespace Quic.TPInt.RISCV64
open Quic.RISCV64.LinuxRAM

def copyFuel (v : CopyMaterial) : Nat :=
  if copyMask v.pointers = 0 then
    4 + (7*copyWords v+1) + (7*(copyByteData v).wire.length+1)
  else 3 + (7*(copyByteData v).wire.length+1)

def stageFuel (i : Fin 3) (p : StagePlan) : Nat :=
  (if i = 0 then 2 else 1) + 7 + 1 + Quic.Vput.RISCV64.fuel p.leaf + 4 + copyFuel p.material

def callFuel (p : CallPlan) : Nat :=
  14 + 6 + 1 + Quic.Vlen.RISCV64.fuel p.width +
    stageFuel 0 (p.stage 0) + stageFuel 1 (p.stage 1) + stageFuel 2 (p.stage 2) + 4 +
    (if finishShort p.finish then 0 else 2 + copyFuel p.finish.payload + 1) + 15

def BoundsExpected : Prop :=
  ∀ (s : RAMMachine) base p, CallEntry s base p →
    CallExecution s base p ∧ callFuel p ≤ 640

end Quic.TPInt.RISCV64
