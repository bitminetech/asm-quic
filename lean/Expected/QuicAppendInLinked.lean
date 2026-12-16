import Expected.QuicTlsAppendAligned

namespace Quic.AppendIn

open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)

-- Link-time coordinates from the seven e854886 linked runners.
def linkedWrapper : Profile → Address
  | .linuxArm => 0x251080
  | .macosArm => 0x100011fa0
  | .windowsArm => 0x14001b580
  | .linuxX86 => 0x242c30
  | .macosX86 => 0x100012ab0
  | .windowsX86 => 0x14001d300
  | .linuxRV => 0x53850

def incomingCalls : Profile → List Address
  | .linuxArm => [0x250db8, 0x250df4, 0x250f08, 0x250f84, 0x250fb4, 0x251040]
  | .macosArm => [0x100011cd8, 0x100011d14, 0x100011e28, 0x100011ea4, 0x100011ed4, 0x100011f60]
  | .windowsArm => [0x14001b2b8, 0x14001b2f4, 0x14001b408, 0x14001b484, 0x14001b4b4, 0x14001b540]
  | .linuxX86 => [0x2428d8, 0x24292d, 0x242a8c, 0x242b26, 0x242b6e, 0x242c09]
  | .macosX86 => [0x100012758, 0x1000127ad, 0x10001290c, 0x1000129a6, 0x1000129ee, 0x100012a89]
  | .windowsX86 => [0x14001cfa8, 0x14001cffd, 0x14001d15c, 0x14001d1f6, 0x14001d23e, 0x14001d2d9]
  | .linuxRV => [0x5363e, 0x5366e, 0x53734, 0x53790, 0x537b4, 0x5381a]

def otherLeafCall : Profile → Address
  | .linuxArm => 0x24d39c
  | .macosArm => 0x10000e2bc
  | .windowsArm => 0x14001789c
  | .linuxX86 => 0x23ec57
  | .macosX86 => 0x10000ead7
  | .windowsX86 => 0x140019327
  | .linuxRV => 0x50802

def tailBytes : Profile → List UInt8
  | .linuxArm => [0x88, 0xee, 0xff, 0x17]
  | .macosArm => [0x88, 0xee, 0xff, 0x17]
  | .windowsArm => [0x88, 0xee, 0xff, 0x17]
  | .linuxX86 => [0xe9, 0xeb, 0xb7, 0xff, 0xff]
  | .macosX86 => [0xe9, 0xeb, 0xb7, 0xff, 0xff]
  | .windowsX86 => [0xe9, 0xeb, 0xb7, 0xff, 0xff]
  | .linuxRV => [0x6f, 0xc0, 0x1f, 0x80]

def tailDisplacement : Profile → Address
  | .linuxArm => -17888
  | .macosArm => -17888
  | .windowsArm => -17888
  | .linuxX86 => -18448
  | .macosX86 => -18448
  | .windowsX86 => -18448
  | .linuxRV => -14336

def linkedLeaf : Profile → Address := Quic.TlsAppend.alignedEntry

def tailLength (p : Profile) : Nat := (tailBytes p).length

end Quic.AppendIn
