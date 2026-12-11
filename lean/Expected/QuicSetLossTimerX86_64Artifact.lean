import Expected.QuicSetLossTimerLinked

namespace Quic.SetLossTimer.X86_64.Artifact

open Quic.PTOPeriod (Word)

/-- The rel32 displacement bytes in the final development x86-64 runners. -/
def image : List UInt8 :=
  (((((Linked.image .linuxX86).set 44 0x70).set 118 0x26).set 180 0x68).set 288 0xfc).set 289 0xed

def spaceOffset : Word := -0x1260

def periodOffset : Word := -0x10e0

end Quic.SetLossTimer.X86_64.Artifact
