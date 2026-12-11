import Expected.QuicSetLossTimerLinked

namespace Quic.SetLossTimer.RISCV64.Artifact

/-- The two changed JAL displacement bytes in the final development RV64GC runner. -/
def image : List UInt8 :=
  ((Linked.image .linuxRV).set 129 0x88).set 209 0x83

def periodDistance : Nat := 3840

end Quic.SetLossTimer.RISCV64.Artifact
