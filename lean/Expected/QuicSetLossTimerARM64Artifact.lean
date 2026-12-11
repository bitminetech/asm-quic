import Expected.QuicSetLossTimerLinked

namespace Quic.SetLossTimer.ARM64.Artifact

open Quic.PTOPeriod (Word)

/-- The four relocated BL bytes in the final development ARM64 runners. -/
def image : List UInt8 :=
  ((((Linked.image .linuxArm).set 48 0x44).set 124 0x31).set 188 0x8d).set 300 0x71

def spaceOffset : Word := -0x12c0

def periodOffset : Word := -0x1110

end Quic.SetLossTimer.ARM64.Artifact
